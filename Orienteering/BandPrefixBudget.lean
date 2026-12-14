import Orienteering.BandPrefixDirect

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

/-- What remains after the direct distance, the error of the flow and
the saving have been paid. This is a function of input vertices. -/
def allowance (I : Instance V) (a x y : V) (R : Rat) :=
  3*(I.d a y-I.d a x)-I.d x y-R-R/3-2*(beta R/8)

omit [DecidableEq V] in
theorem allowance_le (rp : 0 < R) (lim : Strip.Limited I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z) :
    (I.d a y-I.d a x)/4 ≤ allowance I a x y R := by
  obtain ⟨len,short⟩ := Returns.far_projection rp lim far
  have small := (beta_small rp).2
  have g : (I.d a y-I.d a x)/4*4 = I.d a y-I.d a x := Rat.div_mul_cancel (by decide)
  have h : R/3*3 = R := Rat.div_mul_cancel (by decide)
  have k : beta R/8*8 = beta R := Rat.div_mul_cancel (by decide)
  unfold allowance
  grind

omit [DecidableEq V] in
theorem allowance_long (rp : 0 < R) (lim : Strip.Limited I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z) (big : 6*R ≤ I.d a y-I.d a x) :
    3*((I.d a y-I.d a x)/4) ≤ allowance I a x y R := by
  have short := (Returns.far_projection rp lim far).2
  have small := (beta_small rp).2
  have g : (I.d a y-I.d a x)/4*4 = I.d a y-I.d a x := Rat.div_mul_cancel (by decide)
  have h : R/3*3 = R := Rat.div_mul_cancel (by decide)
  have k : beta R/8*8 = beta R := Rat.div_mul_cancel (by decide)
  unfold allowance
  grind

omit [DecidableEq V] in
theorem spend {w : List V} {fee : Rat} (rp : 0 < R)
    (geom : 4*(I.d a y-I.d a x) ≤ 2*length I x y xs + R)
    (pay : fee ≤ allowance I a x y R)
    (le : length I x y w ≤ I.d x y+2*(beta R/8)+fee) :
    Affordable I a R x y xs w := by
  have sv := saving_le rp I a x y xs
  unfold allowance at pay
  exact afford rp (by grind)

def nearLeaf (J : Instance V) (x y : V) (d : List V × V) :=
  min (J.d x d.2) (J.d y d.2)

def leafFee (I J : Instance V) (x y u : V) (l : Rat) (front : List V) (d : List V × V) :=
  4*l*(lower J d-reward I x y [])+prior J u front+2*nearLeaf J x y d

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
