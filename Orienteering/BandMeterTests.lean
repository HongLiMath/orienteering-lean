import Orienteering.BandMeter

namespace Orienteering.Growth.Meter
variable {V U W : Type} {I : Instance V} {n m : Nat}

variable [DecidableEq V] {b : Board V}

def bounded (n : Nat) (b : Board V) :=
  b.data.length ≤ n ∧ b.roots.length ≤ 3*n ∧ b.live.length ≤ 3*n

/-- Read both rows once. Test activity by scanning the current list of
live roots, even when the edge is later rejected. -/
def edge (I : Instance V) (b : Board V) (x y : V) : Result (Option (Offer V)) :=
  let p := find x b.data
  let q := find y b.data
  let u := member p.out.root b.live
  let v := member q.out.root b.live
  let g := I.d x y - p.out.age - q.out.age
  let offer := if p.out.root = q.out.root then none
    else if u.out ∧ v.out then some (g/2,Event.join x y)
    else if u.out ∨ v.out ∨ g = 0 then some (g,Event.join x y)
    else none
  ⟨offer, p.work + q.work + u.work + v.work + 16⟩

def clock (b : Board V) (x : V) : Result (Option (Offer V)) :=
  let p := find x b.data
  let q := find p.out.root b.data
  let u := member p.out.root b.live
  let offer := if u.out ∧ q.out.fixed = false then some (q.out.cash,Event.deactivate x)
    else none
  ⟨offer,p.work+q.work+u.work+8⟩

theorem edge_out (I : Instance V) (b : Board V) (x y : V) :
    (edge I b x y).out = link I b.state x y := by
  simp only [edge,link,Board.state,State.active,State.gap,member_iff]

theorem clock_out (b : Board V) (x : V) :
    (clock b x).out = expiry b.state x := by
  simp only [clock,expiry,Board.state,State.active,member_iff]

def checkCost (n : Nat) := 18*n+22

theorem edge_work (h : bounded n b) (I : Instance V) (x y : V) :
    (edge I b x y).work ≤ checkCost n := by
  have := find_work x b.data
  have := find_work y b.data
  have := member_work (find x b.data).out.root b.live
  have := member_work (find y b.data).out.root b.live
  simp only [bounded] at h
  simp only [edge,checkCost]
  omega

theorem clock_work (h : bounded n b) (x : V) :
    (clock b x).work ≤ checkCost n := by
  have := find_work x b.data
  have := find_work (find x b.data).out.root b.data
  have := member_work (find x b.data).out.root b.live
  simp only [bounded] at h
  simp only [clock,checkCost]
  omega

def testAll (f : V → Result (Option (Offer V))) (tail : Option (Offer V)) :
    List V → Result (Option (Offer V))
  | [] => ⟨tail,1⟩
  | x::xs =>
    let l := f x
    let r := testAll f tail xs
    let v := match l.out,r.out with
      | none,v => v
      | v,none => v
      | some p,some q => some (if p.1 ≤ q.1 then p else q)
    ⟨v,l.work+r.work+5⟩

omit [DecidableEq V] in
theorem test_eq (f : V → Result (Option (Offer V))) (xs : List V) (rest : List (Offer V)) :
    (testAll f (first rest) xs).out = first (xs.filterMap (fun x => (f x).out) ++ rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [testAll,ih,List.filterMap_cons]
    cases (f x).out with
    | none => cases first (xs.filterMap (fun x => (f x).out) ++ rest) <;> rfl
    | some p =>
      simp only [List.cons_append,first]
      cases first (xs.filterMap (fun x => (f x).out) ++ rest) <;> rfl

omit [DecidableEq V] in
theorem test_cost (f : V → Result (Option (Offer V))) (tail : Option (Offer V)) (xs : List V)
    (h : ∀ x, (f x).work ≤ m) : (testAll f tail xs).work ≤ xs.length*(m+5)+1 := by
  induction xs with
  | nil => simp [testAll]
  | cons x xs ih =>
    have := h x
    simp only [testAll,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end Orienteering.Growth.Meter
