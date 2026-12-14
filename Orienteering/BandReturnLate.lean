import Orienteering.BandReturnRecords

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

/-- No demand beyond (x,y) is needed until a strictly rising pair
for which the endpoint bound alone is too large. -/
def Late (I : Instance V) (a x y : V) (R saving : Rat) :=
  let M := disk I x (beta R)
  let J := focused I x M
  let ds := requests x y []
  let B := mark x y x y ds
  let m := ticks I.vertices.length
  let f := level J B x (zoneOf M B) ds (m+1)
  ∀ l r, Consecutive (rates J B x m) l r → f l < f r →
    (I.d a y-I.d a x)/4 < 4*r*(f r-reward I x y []) →
    ReturnsPay I J a x y B M ds m R saving l r ∨
    Joins (Available I J a x y B M ds m R saving l r) l (f l) (f r) ∨
    Patches I J a x y B M ds m R saving l r ∨ Financed I J a x y B M ds m R saving l r

theorem late_grid (rp : 0 < R) (lim : Strip.Limited I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z)
    {saving : Rat} (p : Late I a x y R saving) :
    ReturnGrid I a x y R saving (requests x y []) := by
  let M := disk I x (beta R)
  let J := focused I x M
  let ds := requests x y []
  let B := mark x y x y ds
  let m := ticks I.vertices.length
  let f := level J B x (zoneOf M B) ds (m+1)
  refine ⟨.inr (.inr (.inr (early_zero rp lim far))),?_⟩
  intro l r adj
  by_cases rise : f l < f r
  · by_cases pay : 4*r*(f r-reward I x y []) ≤ (I.d a y-I.d a x)/4
    · exact .inl ⟨r,(ends adj).2,pay,Rat.le_refl⟩
    exact .inr (p l r adj rise (Rat.not_le.mp pay))
  exact .inr (.inr (.inl (.stop (Rat.not_lt.mp rise))))

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
