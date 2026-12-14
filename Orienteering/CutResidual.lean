import Orienteering.CutLimit
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}


/-- The part of an edge price collected by blocks avoiding Q. -/
def meets (Q D : Region V) := ∃ v, D v ∧ Q v

def free (Q : Region V) (x y : V) (D : Region V) : Rat :=
  if meets Q D then 0 else across x y D

def spent (Q : Region V) (x : V) (D : Region V) : Rat :=
  if meets Q D then atPoint x D else 0

omit [DecidableEq V] in
theorem across_bounds (x y : V) (D : Region V) :
    0 ≤ across x y D ∧ across x y D ≤ 1 := by
  unfold across indicator; split <;> grind

omit [DecidableEq V] in
theorem free_weights (Q : Region V) (x y : V) : Weights (free Q x y) := by
  constructor
  · unfold free across indicator
    simp [Prune.full]
  intro D
  have := across_bounds x y D
  unfold free; split <;> grind

omit [DecidableEq V] in
theorem paid_edge (Q : Region V) (x y : V) (D : Region V) :
    across x y D ≤ free Q x y D + spent Q x D + spent Q y D := by
  unfold free spent
  split
  · unfold across indicator atPoint; split <;> split <;> split <;> grind
  grind

theorem period_nn (s : State V) (pos : 0 ≤ t) (nn : ∀ D, 0 ≤ g D) :
    0 ≤ period s t g := by
  apply total_nonneg
  intro v _
  exact Rat.mul_nonneg (nn _) (by unfold State.increase; split <;> grind)

theorem period_le {g' : Region V → Rat} (s : State V) (pos : 0 ≤ t)
    (le : ∀ D, g D ≤ g' D) : period s t g ≤ period s t g' := by
  apply sum_le
  intro v _
  exact Rat.mul_le_mul_of_nonneg_right (le _) (by unfold State.increase; split <;> grind)

theorem period_add (s : State V) (t : Rat) (f g : Region V → Rat) :
    period s t (fun D => f D + g D) = period s t f + period s t g := by
  unfold period
  rw [← add_sum]
  apply congr_total
  intro _ _
  rw [Rat.add_mul]

theorem prices_le {g' : Region V → Rat} (h : History I A lam fs s)
    (le : ∀ D, g D ≤ g' D) : prices fs g ≤ prices fs g' := by
  induction h with
  | beginRun => exact Rat.le_refl
  | @event fs s o prev ok ih =>
    have := period_le s (delay prev.sound ok) le
    rw [prices_next,prices_next]
    grind

theorem prices_add (fs : List (Frame V)) (f g : Region V → Rat) :
    prices fs (fun D => f D + g D) = prices fs f + prices fs g := by
  unfold prices
  rw [← add_sum]
  exact congr_total _ (fun _ _ => period_add ..)

end

end Orienteering.Growth.Cuts
