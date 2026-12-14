import Orienteering.BandReturnFar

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

omit [DecidableEq V] in
theorem saving_le (pos : 0 < R) (I : Instance V) (a x y : V) (xs : List V) :
    targetSaving I a R x y xs ≤ R/3 := by
  have h : R/3*3 = R := Rat.div_mul_cancel (by decide)
  unfold targetSaving
  split <;> grind

private theorem enough {j b p R e w t d : Rat} (rp : 0 < R) (beta : 5*b ≤ R)
    (low : 4*p ≤ 2*j+R) (gain : t ≤ R/3)
    (far : 2*R ≤ p) (direct : d ≤ 2*p) (reserve : e ≤ p/4)
    (le : w ≤ d+e+2*(b/8)) : w+p+t ≤ 2*j := by
  have h : R/3*3 = R := Rat.div_mul_cancel (by decide)
  have g : p/4*4 = p := Rat.div_mul_cancel (by decide)
  have m : b/8*8 = b := Rat.div_mul_cancel (by decide)
  grind

theorem low_row (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (geom : 4*(I.d a y-I.d a x) ≤ 2*length I x y xs + R)
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ r ∈ rates J B x m,
      4*r*(f r-reward I x y []) ≤ (I.d a y-I.d a x)/4 →
      ∃ w ∈ trial sc I a R x y, Affordable I a R x y xs w ∧ f r ≤ reward I x y w := by
  intro M J ds B m f r mem pay
  obtain ⟨w,mw,re,le⟩ := unaugmented sc rp nd sm lim r mem
  have ⟨farP,direct⟩ := Returns.far_projection rp lim far
  exact ⟨w,mw,afford rp (enough rp (beta_small rp).2 geom (saving_le rp I a x y xs)
    farP direct pay le),re⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
