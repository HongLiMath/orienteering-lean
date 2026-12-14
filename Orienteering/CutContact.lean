import Orienteering.CutResidual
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


/-- Distance measured by a subfamily of the surviving cuts. -/
structure Residual (I : Instance V) (Q : Region V) (μ : V → V → Rat)
    (fs : List (Frame V)) : Prop where
  diag : ∀ x, μ x x = 0
  symm : ∀ x y, μ x y = μ y x
  triangle : ∀ x y z, μ x z ≤ μ x y + μ y z
  low : ∀ x y, μ x y + prices fs (free Q x y) ≤ I.d x y

theorem Residual.past (h : Residual I Q μ (fs ++ [⟨s,o⟩])) (nn : 0 ≤ o.1) :
    Residual I Q μ fs := by
  refine ⟨h.diag,h.symm,h.triangle,?_⟩
  intro v w
  have bound := h.low v w
  rw [prices_next] at bound
  have := period_nn (g := free Q v w) s nn (fun D => ((free_weights Q v w).bounded D).1)
  grind

theorem Residual.tight (b : Residual I Q μ fs) (h : History I A lam fs s)
    (e : prices fs (across x y) = I.d x y) :
    μ x y ≤ prices fs (spent Q x) + prices fs (spent Q y) := by
  have le := prices_le h (paid_edge Q x y)
  rw [prices_add,prices_add,e] at le
  have := b.low x y
  grind

def reaches (s : State V) (Q : Region V) (x : V) := meets Q (s.cell x)

omit [DecidableEq V] in
theorem reaches_eq (eq : s.rep x = s.rep y) : reaches s Q x ↔ reaches s Q y := by
  simp only [reaches,meets,State.cell,eq]

theorem frozen (s : State V) (t : Rat) (fresh : ¬reaches s Q x) :
    period s t (spent Q x) = 0 := by
  refine Eq.trans (congr_total s.roots ?_) (sum_zero _)
  intro r _
  unfold spent
  by_cases eq : s.rep r = s.rep x
  · have no : ¬meets Q (s.cell r) := fun h => fresh ((reaches_eq eq).mp h)
    rw [if_neg no,Rat.zero_mul]
  simp [atPoint,State.cell,Ne.symm eq,Rat.zero_mul]

theorem spend_le (a : Sound I A s) (nn : 0 ≤ t) (Q : Region V) (x : V) :
    period s t (spent Q x) ≤ t := by
  have le : period s t (spent Q x) ≤ period s t (atPoint x) := by
    apply period_le _ nn
    intro D
    unfold spent atPoint
    split <;> split <;> grind
  rw [vertex_period a] at le
  unfold State.increase at le
  split at le <;> grind

structure Contact (Q : Region V) (μ : V → V → Rat) (fs : List (Frame V)) (s : State V) : Prop where
  zero : ∀ v, ¬reaches s Q v → prices fs (spent Q v) = 0
  flat : ∀ v w, ¬reaches s Q v → s.rep v = s.rep w → μ v w ≤ 0
  near : ∀ v, reaches s Q v → ∃ w, Q w ∧ s.rep v = s.rep w ∧
    μ v w + prices fs (spent Q v) ≤ time fs

end

end Orienteering.Growth.Cuts
