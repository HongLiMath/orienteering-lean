import Orienteering.PriceSort

namespace Orienteering.Growth.Param.PriceGrid
open Meter Poly
variable {V : Type} [DecidableEq V] {I : Instance V} {b : Board V}
  {A : V → Bool} {t l h r : Rat} {e : Test V} {k m n j : Nat} {w : Range}

theorem sorted_unique {xs ys : List Rat} (p : xs.Perm ys)
    (xord : xs.Pairwise (· ≤ ·)) (yord : ys.Pairwise (· ≤ ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero p.length_eq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => have := p.length_eq; simp at this
    | cons y ys =>
      have a := List.pairwise_cons.mp xord
      have b := List.pairwise_cons.mp yord
      have le : x ≤ y := by
        rcases List.mem_cons.mp (p.symm.subset (List.mem_cons_self ..)) with rfl|h
        · exact Rat.le_refl
        exact a.1 _ h
      have ge : y ≤ x := by
        rcases List.mem_cons.mp (p.subset (List.mem_cons_self ..)) with rfl|h
        · exact Rat.le_refl
        exact b.1 _ h
      have eq := Rat.le_antisymm le ge
      subst y
      exact congrArg (List.cons x) (ih (List.Perm.cons_inv p) a.2 b.2)

/-- Equality of lists, including multiplicities, is needed because the
interpolation loop inspects consecutive entries. -/
theorem sort_eq (xs : List Rat) :
    (sort xs).out = xs.mergeSort (fun a b => decide (a ≤ b)) := by
  have h := List.sorted_mergeSort (le := fun a b : Rat => decide (a ≤ b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Rat.le_trans)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => Rat.le_total) xs
  exact sorted_unique ((sort_perm xs).trans (List.mergeSort_perm ..).symm)
    (sort_order xs) (by simpa only [decide_eq_true_eq] using h)

def arrange (h : Rat) (xs : List Rat) : Result (List Rat) :=
  let b := sort (xs.filter fun x => decide (0 ≤ x ∧ x ≤ h))
  ⟨0 :: (b.out ++ [h]),b.work+12*xs.length+8⟩

def orderCost (n : Nat) := n*(5*n+8)+2+12*n+8

theorem arrange_eq (h : Rat) (xs : List Rat) : (arrange h xs).out = ordered h xs := by
  simp only [arrange,sort_eq,ordered,core]

theorem arrange_le {xs : List Rat} (h : Rat) (size : xs.length ≤ n) :
    (arrange h xs).work ≤ orderCost n := by
  have le := Nat.le_trans (List.length_filter_le (fun x => decide (0 ≤ x ∧ x ≤ h)) xs) size
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.le_trans (sort_work _) (Nat.add_le_add_right (Nat.mul_le_mul le
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)) _))
    (Nat.mul_le_mul_left _ size)) _

theorem orderCost_poly : Poly orderCost :=
  (((input.times (((constant 5).times input).plus (constant 8))).plus (constant 2)).plus
    ((constant 12).times input)).plus (constant 8)

end Orienteering.Growth.Param.PriceGrid
