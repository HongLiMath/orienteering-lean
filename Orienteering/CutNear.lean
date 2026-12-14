import Orienteering.CutEarly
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

variable {v : V} {ρ : Rat}


theorem early_bound (h : History I A lam fs s) (a : A x = true) (b : A y = true)
    (nn : 0 ≤ ρ) (close : near Q I x y ρ) (rs : Residual I Q μ fs)
    (le : ∀ u v, μ u v ≤ I.d u v) (v : V) :
    let e := prices fs (early Q x y v)
    0 ≤ e ∧ e ≤ ρ ∧ (e ≠ 0 → μ x v ≤ 2*ρ ∨ μ y v ≤ 2*ρ) := by
  induction h with
  | beginRun => exact ⟨Rat.le_refl,nn,fun ne => False.elim (ne rfl)⟩
  | @event fs s o old ok ih =>
    have pos := delay old.sound ok
    have prior := rs.past pos
    specialize ih prior
    dsimp only at ih ⊢
    by_cases z : period s o.1 (early Q x y v) = 0
    · rw [prices_next,z,Rat.add_zero]; exact ih
    obtain ⟨hit,nx,ny⟩ := touches z
    have hi := reached_by old a b ok close hit nx ny
    refine ⟨?_,Rat.le_trans (early_le (old.event ok) v) hi,?_⟩
    · rw [prices_next]
      exact Rat.add_nonneg ih.1 (period_nn s pos (by
        intro D; unfold early atPoint; split <;> (try split) <;> grind))
    intro _
    obtain ⟨w,m,_,cost⟩ := contact_bound old prior hit
    rw [time_next] at hi
    rw [rs.symm] at cost
    rcases close _ m with low | high
    · left
      have := rs.triangle x w v
      have := le x w
      grind
    right
    have := rs.triangle y w v
    have := le y w
    grind

end

end Orienteering.Growth.Cuts
