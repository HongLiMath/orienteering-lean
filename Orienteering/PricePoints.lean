import Orienteering.PriceOrder

namespace Orienteering.Growth.Param.PriceGrid
open Meter Poly
variable {V : Type} [DecidableEq V] {I : Instance V} {b : Board V}
  {A : V → Bool} {t l h r : Rat} {e : Test V} {k m n j : Nat} {w : Range}

def sampleRow (I : Instance V) (A : V → Bool) (h t : Rat) : Result (List Rat) :=
  let p := walk (fun e => changeAt I A t e h) (checks I)
  ⟨p.out,p.work+12*(checks I).length+8⟩

def sampleCost (n : Nat) := testCount n*(changeCost n+2)+1+12*testCount n+8

theorem sampleRow_le (I : Instance V) (A : V → Bool) (pos : 0 ≤ h) (t : Rat) :
    (sampleRow I A h t).work ≤ sampleCost I.vertices.length := by
  have sz := test_count (I := I) (Nat.le_refl _)
  have le := walk_work (fun e => changeAt I A t e h) (checks I)
    (fun e _ => changeAt_le I A t e pos)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans le
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ sz) _)) (Nat.mul_le_mul_left _ sz)) _

def count (n m : Nat) := n*(m+1)+n+(m+1)*testCount n

theorem points_length (I : Instance V) (A : V → Bool) (h D η : Rat) (m : Nat) :
    (localPoints I A h D η m).length ≤ count I.vertices.length m := by
  rw [localPoints,List.length_append,List.length_append,List.length_map]
  refine Nat.add_le_add (Nat.add_le_add (breaks_count ..) (Nat.le_refl _)) ?_
  have sz := test_count (I := I) (Nat.le_refl _)
  refine Nat.le_trans (flat_bound (k := testCount I.vertices.length) ?_)
    (Nat.mul_le_mul_right _ ?_)
  · intro t _
    rw [List.length_map]
    exact sz
  simp [moments]

def collect (I : Instance V) (A : V → Bool) (h D η : Rat) (m : Nat) : Result (List Rat) :=
  let p := walk (sampleRow I A h) (moments η m)
  let xs := breaks I η m ++ I.vertices.map (fun z => D / I.w z) ++ p.out.flatten
  ⟨xs,p.work+20*count I.vertices.length m+12*(m+1)+12⟩

def collectCost (n m : Nat) := (m+1)*(sampleCost n+2)+1+20*count n m+12*(m+1)+12

theorem collect_eq (I : Instance V) (A : V → Bool) (h D η : Rat) (m : Nat) :
    (collect I A h D η m).out = localPoints I A h D η m := by
  simp only [collect,sampleRow,walk_out,changeAt_eq,localPoints,List.flatMap_def]

theorem collect_le (I : Instance V) (A : V → Bool) (pos : 0 ≤ h) (D η : Rat) (m : Nat) :
    (collect I A h D η m).work ≤ collectCost I.vertices.length m := by
  have le := walk_work (sampleRow I A h) (moments η m) (fun t _ => sampleRow_le I A pos t)
  have len : (moments η m).length = m+1 := by simp [moments]
  rw [len] at le
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right le _) _) _

theorem sampleCost_poly : Poly sampleCost :=
  (((test_poly.times (changeCost_poly.plus (constant 2))).plus (constant 1)).plus
    ((constant 12).times test_poly)).plus (constant 8)

end Orienteering.Growth.Param.PriceGrid
