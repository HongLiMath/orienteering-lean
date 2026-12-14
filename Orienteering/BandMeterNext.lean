import Orienteering.BandMeterTests

namespace Orienteering.Growth.Meter
variable {V U W : Type} {I : Instance V} {n m : Nat}

variable [DecidableEq V] {b : Board V}

/-- Streaming minimum. The suffix starts with the best expiry,
so that a tie is broken in favor of a link. -/
def testRows (I : Instance V) (b : Board V) : List V → Result (Option (Offer V))
  | [] => testAll (clock b) none I.vertices
  | x::xs =>
    let r := testRows I b xs
    let p := testAll (edge I b x) r.out I.vertices
    ⟨p.out,r.work+p.work+2⟩

def choose (I : Instance V) (b : Board V) :=
  let k := b.roots.length
  if k ≤ 1 then (⟨none,k+3⟩ : Result (Option (Offer V)))
  else
    let p := testRows I b I.vertices
    ⟨p.out,k+3+p.work⟩

theorem testRows_out (I : Instance V) (b : Board V) (xs : List V) :
    (testRows I b xs).out = first
      (xs.flatMap (fun x => I.vertices.filterMap (link I b.state x)) ++
        I.vertices.filterMap (expiry b.state)) := by
  induction xs with
  | nil =>
    have h := test_eq (clock b) I.vertices []
    simpa only [testRows,first,clock_out,List.flatMap_nil,List.nil_append,List.append_nil] using h
  | cons x xs ih =>
    simp only [testRows,ih,List.flatMap_cons,List.append_assoc,test_eq,edge_out]

theorem choose_eq (I : Instance V) (b : Board V) :
    (choose I b).out = next I b.state := by
  rw [choose,next]
  dsimp only
  split
  · exact (if_pos ‹b.roots.length ≤ 1›).symm
  rw [if_neg (show ¬ b.state.roots.length ≤ 1 from ‹¬ b.roots.length ≤ 1›)]
  exact testRows_out I b I.vertices

def rowBound (n : Nat) := n*(checkCost n+5)+1
def selection (n : Nat) := 3*n+3+(n*(rowBound n+2)+rowBound n)

theorem testRows_bound (h : bounded I.vertices.length b) (xs : List V) :
    (testRows I b xs).work ≤ xs.length*(rowBound I.vertices.length+2) +
      rowBound I.vertices.length := by
  induction xs with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact test_cost (clock b) none I.vertices (clock_work h)
  | cons x xs ih =>
    have t : (testAll (edge I b x) (testRows I b xs).out I.vertices).work ≤
        rowBound I.vertices.length := test_cost _ _ _ (edge_work h I x)
    simp only [testRows,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem choose_bound (h : bounded I.vertices.length b) :
    (choose I b).work ≤ selection I.vertices.length := by
  have := h.2.1
  have t := testRows_bound h I.vertices
  unfold choose selection
  dsimp only
  split <;> dsimp only <;> omega

end Orienteering.Growth.Meter
