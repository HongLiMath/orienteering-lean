import Orienteering.CarveOuter

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}


/-- The maximum pair can prevent a cut only between its projections.
The potential pays for crossing that range once. -/
def paid (T R H : Rat) : Rat :=
  if H ≤ T then 0 else if 2*(H-T) ≤ R then 2*(H-T) else R

theorem paid_range (T H : Rat) (nn : 0 ≤ R) :
    0 ≤ paid T R H ∧ paid T R H ≤ R := by
  unfold paid
  repeat' split
  all_goals grind

theorem paid_step {F Q : Rat} (nn : 0 ≤ R) (inc : H ≤ F) (le : Q ≤ F) :
    0 ≤ paid T R F - paid T R H ∧
    (T ≤ H → 2*(Q-T) ≤ R → 2*(Q-H) ≤ paid T R F - paid T R H) := by
  unfold paid
  repeat' split
  all_goals grind

def descent (p q : Rat) := if p ≤ q then 0 else p-q

def potential (T R H L p : Rat) := 2*H + 2*L - 3*p - paid T R H

/-- H is a prefix maximum, Q a suffix minimum. -/
theorem step_progress {p q : Rat} (nn : 0 ≤ R) (left : p ≤ H) (right : L ≤ q)
    (blocked : 2*H ≤ p+q → p+q < 2*L → T ≤ H ∧ 2*(L-T) ≤ R) :
    potential T R (if H ≤ q then q else H) L q ≤
      potential T R H (if p ≤ L then p else L) p + 3*descent p q := by
  let F := if H ≤ q then q else H
  have p₁ : H ≤ F := by unfold F; split <;> grind
  have p₂ : L ≤ F := by unfold F; split <;> grind
  obtain ⟨mono,inside⟩ := paid_step (T:=T) nn p₁ p₂
  have margin : p+q < 2*L → 2*H ≤ p+q → 2*(L-H) ≤ paid T R F - paid T R H := by
    intro a b
    exact inside (blocked b a).1 (blocked b a).2
  have total : 2*(L-H) ≤ paid T R F - paid T R H ∨ 2*L ≤ p+q ∨ p+q < 2*H := by
    by_cases b : 2*H ≤ p+q
    · by_cases a : p+q < 2*L
      · exact .inl (margin a b)
      exact .inr (.inl (Rat.not_lt.mp a))
    exact .inr (.inr (Rat.not_le.mp b))
  clear margin blocked p₁ p₂ inside
  unfold F at mono total
  unfold potential descent
  by_cases h₁ : H ≤ q <;> by_cases h₂ : p ≤ L <;> by_cases h₃ : p ≤ q <;>
    simp only [h₁,h₂,h₃,if_true,if_false] at mono total ⊢ <;> grind

end Orienteering.Discount.Carve.Scales
