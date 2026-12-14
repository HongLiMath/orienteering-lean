import Orienteering.BandMeterAdvance

namespace Orienteering.Growth.Meter
variable {V U W : Type} {I : Instance V} {n m : Nat}

variable [DecidableEq V] {b : Board V}

/-- Both uses of this scan have at most two comparisons per entry. -/
def retain (test : V → Bool) : List V → Result (List V)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let r := retain test xs
    ⟨if test x then x::r.out else r.out, r.work+6⟩

omit [DecidableEq V] in
theorem retain_eq (test : V → Bool) (xs : List V) :
    (retain test xs).out = xs.filter test ∧ (retain test xs).work ≤ 6*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    constructor
    · simp only [retain,List.filter_cons,ih.1]
    have := ih.2
    simp only [retain,List.length_cons]
    omega

def joinRow (b : Board V) (a c z : V) : Result (Entry V) :=
  let p := find a b.data
  let q := find c b.data
  let r := find z b.data
  let root := if r.out.root = c then a else r.out.root
  let flag := if z = a then p.out.fixed || q.out.fixed else r.out.fixed
  let cash := if z = a then p.out.cash + q.out.cash else r.out.cash
  ⟨⟨root,flag,cash,r.out.age⟩,p.work+q.work+r.work+12⟩

def joinBoards (I : Instance V) (b : Board V) (x y : V) : Result (Board V) :=
  let u := find x b.data
  let v := find y b.data
  let a := u.out.root
  let c := v.out.root
  let rs := retain (· != c) b.roots
  let ls := retain (fun r => r != a && r != c) b.live
  let next := fill I rs.out (a::ls.out) (joinRow b a c)
  ⟨next.out,u.work + v.work + rs.work + ls.work + next.work + 4⟩

def retire (b : Board V) (x : V) : Result (Board V) :=
  let p := find x b.data
  let live := retain (· != p.out.root) b.live
  ⟨{ b with live := live.out },p.work+live.work+2⟩

def modify (I : Instance V) (b : Board V) : Event V → Result (Board V)
  | .join x y => joinBoards I b x y
  | .deactivate x => retire b x

theorem modify_eq (I : Instance V) (b : Board V) (e : Event V) :
    (modify I b e).out.state = change I b.state e := by
  cases e with
  | join x y =>
    simp only [modify,joinBoards,fill_state]
    simp only [change,State.merge,column_eq,joinRow,Board.state,(retain_eq _ _).1]
  | deactivate x =>
    simp only [modify,retire,change,State.retire,Board.state,(retain_eq _ _).1]

theorem join_work (h : bounded n b) (a c z : V) :
    (joinRow b a c z).work ≤ 9*n+18 := by
  have := h.1
  have := find_work a b.data
  have := find_work c b.data
  have := find_work z b.data
  simp only [joinRow]
  omega

def modifyCost (n : Nat) := n*(9*n+21)+42*n+12

theorem modify_bound (h : bounded I.vertices.length b) (e : Event V) :
    (modify I b e).out.data.length ≤ I.vertices.length ∧
    (modify I b e).work ≤ modifyCost I.vertices.length := by
  have := h.1
  have := h.2.1
  have := h.2.2
  cases e with
  | join x y =>
    let a := (find x b.data).out.root
    let c := (find y b.data).out.root
    let rs := retain (· != c) b.roots
    let ls := retain (fun r => r != a && r != c) b.live
    have := find_work x b.data
    have := find_work y b.data
    have rr : rs.work ≤ 6*b.roots.length+1 := (retain_eq ..).2
    have lr : ls.work ≤ 6*b.live.length+1 := (retain_eq ..).2
    obtain ⟨len,cost⟩ := fill_bound I rs.out (a::ls.out) _ (join_work h a c)
    refine ⟨Nat.le_of_eq len,?_⟩
    simp only [modify,joinBoards,modifyCost]
    dsimp only [rs,ls,a,c] at rr lr cost
    rw [show 9*I.vertices.length+18+3=9*I.vertices.length+21 by omega] at cost
    omega
  | deactivate x =>
    have := find_work x b.data
    have := (retain_eq (· != (find x b.data).out.root) b.live).2
    simp only [modify,retire,modifyCost]
    omega

end Orienteering.Growth.Meter
