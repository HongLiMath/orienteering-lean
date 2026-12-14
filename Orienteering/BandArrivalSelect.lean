import Orienteering.BandArrivalDouble

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

variable {ps : List (Pairs V × Pairs V)} {Q : Pairs V × Pairs V → Prop} {N b₀ : Rat}

theorem nonnegative (hist : History J A l fs s) (H F : Pairs V) :
    0 ≤ prior J A fs H F := by
  rw [← Param.prices_zero (V:=V) fs]
  apply Cuts.prices_le hist
  intro D
  unfold only
  split <;> decide

/-- Among any nonempty selection of steps there is one whose new
charge, net of all previous credits, is at most B/(2^h-1). -/
theorem select (hist : History J A l fs s) (seq : Sequence J A H ps)
    (hit : ∃ p ∈ ps, Q p)
    (cap : ∀ p ∈ ps, prior J A fs H p.2 ≤ N) :
    ∃ p ∈ ps, Q p ∧ opening J A fs p ≤ prior J A fs H p.1 + N/(factor Q ps-1) := by
  apply Classical.byContradiction
  intro no
  have bad : ∀ p ∈ ps, Q p →
      prior J A fs H p.1 + N/(factor Q ps-1) < opening J A fs p :=
    fun p m q => Rat.not_le.mp (fun h => no ⟨p,m,q,h⟩)
  have nn : 0 ≤ N := by
    obtain ⟨p,m,_⟩ := hit
    exact Rat.le_trans (nonnegative hist H p.2) (cap p m)
  have h := (amplified hist seq (H:=H) (fun _ m => m)
    (by rw [initial]; exact nn) cap bad).2 hit
  rw [initial,Rat.zero_add] at h
  have gt := factor_large hit
  have val : N/(factor Q ps-1)*(factor Q ps-1) = N :=
    Rat.div_mul_cancel (Rat.ne_of_gt (by grind))
  grind

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
