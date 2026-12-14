import Orienteering.BandReturnLow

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

/-- All thresholds used here come from the unaugmented input table.
The comparison route supplies neither the threshold nor its row. -/
def Early (I : Instance V) (a x y : V) (R z : Rat) :=
  let M := disk I x (beta R)
  let J := focused I x M
  let ds := requests x y []
  let B := mark x y x y ds
  let m := ticks I.vertices.length
  let f := level J B x (zoneOf M B) ds (m+1)
  ∃ r ∈ rates J B x m, 4*r*(f r-reward I x y []) ≤ (I.d a y-I.d a x)/4 ∧ z ≤ f r

theorem early_zero (rp : 0 < R) (lim : Strip.Limited I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    Early I a x y R (level J B x (zoneOf M B) ds (m+1) 0) := by
  intro M J ds B m
  refine ⟨0,.head _,?_,Rat.le_refl⟩
  rw [Rat.mul_zero,Rat.zero_mul]
  have le := (Returns.far_projection rp lim far).1
  have eq : (I.d a y-I.d a x)/4*4 = I.d a y-I.d a x := Rat.div_mul_cancel (by decide)
  grind

theorem early_success (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (geom : 4*(I.d a y-I.d a x) ≤ 2*length I x y xs + R)
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z)
    (test : Early I a x y R g) (hit : reward I x y xs ≤ g) :
    Success sc I a R x y xs := by
  obtain ⟨r,mem,ok,le⟩ := test
  obtain ⟨w,mw,cheap,re⟩ := low_row sc rp nd sm lim geom far r mem ok
  exact ⟨w,mw,cheap,Rat.le_trans hit (Rat.le_trans le re)⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
