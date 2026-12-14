import Orienteering.CutSplitPrice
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

open Trim


def closeToEnds (I : Instance V) (p : V → Bool) (x y : V) (ρ : Rat) :=
  ∀ z, p z = false → I.d x z ≤ ρ ∨ I.d y z ≤ ρ

omit [DecidableEq V] in
theorem close_marked (nn : 0 ≤ ρ) (close : closeToEnds I p x y ρ) :
    near (marked p x y) I x y ρ := by
  rintro z (rfl|rfl|no)
  · left; rw [I.diag]; exact nn
  · right; rw [I.diag]; exact nn
  exact close z no

theorem estimates (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) (nn : 0 ≤ ρ) (close : closeToEnds I p x y ρ) (v w : V) :
    let fs := (run I A lam).periods
    let gs := (run (muted I p) A lam).periods
    let T := meetTime fs x y
    let H := prices gs (across x y)
    let φ := coordinate fs x y
    let ψ := coordinate gs x y
    φ v = T ∨ φ w = T ∨ ∃ u z, Near H ρ (ψ v) u ∧ Near H ρ (ψ w) z ∧
      gap (ψ v) (ψ w) ≤ gap (φ v) (φ w) + (I.d v w - prices fs (across v w)) + u + z := by
  dsimp only
  by_cases nv : coordinate (run I A lam).periods x y v = meetTime (run I A lam).periods x y
  · exact .inl nv
  right
  by_cases nw : coordinate (run I A lam).periods x y w = meetTime (run I A lam).periods x y
  · exact .inl nw
  right
  have h := (record I A pos).1
  have k := (record (muted I p) A pos).1
  have rs := sep_residual I p a pos y
  have near := near_charge h a b k nn (close_marked nn close) rs
  refine ⟨_,_,near v,near w,?_⟩
  rw [coordinate_dist k,coordinate_dist h]
  have := edge_split h a b (marked p x y) nv nw
  have := rs.low v w
  grind

end

end Orienteering.Growth.Cuts
