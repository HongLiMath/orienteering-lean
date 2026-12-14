import Orienteering.CutEstimate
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


/-- The coordinate computed with the muted prizes determines the cuts.
The full run enters only the analysis of how far they are contracted. -/
def contracted (fs gs : List (Frame V)) (x y : V) (ρ : Rat) (v : V) :=
  coord (meetTime fs x y) (prices gs (across x y)) ρ (coordinate gs x y v)

theorem heights (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) (nn : 0 ≤ ρ) (p : V → Bool)
    (big : 6*ρ < prices (run I A lam).periods (across x y)) :
    Range (meetTime (run I A lam).periods x y)
      (prices (run (muted I p) A lam).periods (across x y)) ρ := by
  have h := later I p a b pos
  rw [meet_total (record I A pos).1 a b] at h big
  exact ⟨nn,big,h⟩

theorem deletion (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) (nn : 0 ≤ ρ) (close : closeToEnds I p x y ρ)
    (big : 6*ρ < prices (run I A lam).periods (across x y)) (v w : V) :
    let fs := (run I A lam).periods
    let gs := (run (muted I p) A lam).periods
    let u := contracted fs gs x y ρ
    gap (u v) (u w) ≤ sepDist fs x y v w + (I.d v w - prices fs (across v w)) := by
  have orig := (record I A pos).1
  have ht := heights a b pos nn p big
  have paid : 0 ≤ I.d v w - prices (run I A lam).periods (across v w) := by
    have := orig.feasible v w
    grind
  have done := Trim.edge ht paid (refined_at I p a b pos v ρ) (refined_at I p a b pos w ρ)
    (estimates a b pos nn close v w)
  rw [coordinate_dist orig] at done
  exact done

end

end Orienteering.Growth.Cuts
