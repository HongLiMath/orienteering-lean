import Orienteering.BandDualAnchors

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

/-- Any row of the input grid can bound the comparison length,
independently of the row used to supply the output walk. -/
def Floor (I J : Instance V) (x y : V) (B M : V → Bool)
    (ds : Pairs V) (m : Nat) (R k b : Rat) :=
  b ≤ total (metric I) ds ∨
    ∃ l ∈ rates J B x m, ∃ vs, Covers J B (rowArcs J x B M ds m l) vs ∧
      b + beta R/8 ≤ line J x y B M ds m l vs k

theorem floor_sound (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ k, k ≤ reward I x y xs → ∀ b, Floor I J x y B M ds m R k b →
      b ≤ length I x y xs := by
  intro M J ds B m k under b fee
  rcases fee with direct|⟨l,mem,vs,rep,le⟩
  · exact Rat.le_trans direct (via_anchors rp lim sel)
  have lp := nonneg_rates J B x mem
  have charges := line_mono J x y B M ds m lp vs under
  have upper := line_le rp nd sm lim sel l lp vs rep
  have e := Rat.le_trans le (Rat.le_trans charges upper)
  grind


end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
