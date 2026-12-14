import Orienteering.BandCommonMissed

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

def base (J : Instance V) (x y : V) (A : V → Bool) (l k : Rat) :=
  4*(prices (Growth.run J A l).periods (met (vertices x y J.vertices)) +
    l*(k - reward J x y J.vertices))

def bill (J : Instance V) (fs : List (Frame V)) (G : Pairs V) (vs : List V) (c : Rat) :=
  charge J fs vs G - 4*prices fs (met (members vs)) + 2*c

private theorem at_left {a b d g h i j k l s t w : Rat} :
    2*(h+2*(a+l*(k-b)-d-g))+2*j+(s-4*i-(h-4*g))+2*w-h =
    4*(a+l*(t-b))+(s-4*i-4*d+2*j)+2*w-4*l*(t-k) := by grind

theorem left_exact (I J : Instance V) (x y : V) (A M : V → Bool)
    (ds : Pairs V) (m : Nat) (l : Rat) (vs : List V) (c : Rat) (z : V)
    (F : Pairs V) (d : List V × V) (k : Rat) :
    let fs := (Growth.run J A l).periods
    let H := rowArcs J x A M ds m l
    total (metric J) H = total (metric I) H →
    leftBound I J x y A M ds m l vs c z F d = base J x y A l k +
      bill J fs F vs c + 2*prices fs (across z d.2) - 4*l*(k-lower J d) := by
  intro fs H eq
  simp only [leftBound]
  unfold H at eq
  rw [← eq]
  exact at_left

private theorem at_right {a b d g h i j k l s u t z r e p : Rat}
    (eq : a = d+g+p) (eq' : s = i+j+z)
    (near : p ≤ z+2*e) (order : l ≤ r) (high : k ≤ b) :
    2*(h+2*(a+r*(k-b)-d-g))+2*u-h ≤
    4*(s+l*(t-b))+(h-4*j-4*i+2*u)+4*l*(k-t)+8*e := by
  have le := Rat.mul_le_mul_of_nonneg_right order (show 0 ≤ b-k by grind)
  grind

theorem right_shift (I J : Instance V) (y : V) (A M : V → Bool) (ds : Pairs V)
    (fixed : A x) (pair : Consecutive (rates J A x m) l r)
    (pin : ∃ v, v ∈ vs) (c k : Rat) :
    let fs := (Growth.run J A l).periods
    let G := rowArcs J x A M ds m r
    let f := level J A x (zoneOf M A) ds (m+1)
    total (metric J) G = total (metric I) G →
    rightBound I J x y A M ds m r vs c ≤ base J x y A l k +
      bill J fs G vs c + 4*l*(f r-k)+8*Param.error J.vertices.length (mesh J x m) := by
  intro fs G f eq
  have cover : ∀ v, v ∈ route x y J.vertices := all_vertices J x y
  have hi : f r ≤ reward J x y J.vertices :=
    value_mono J (fun v _ => cover v)
  simp only [rightBound]
  unfold G at eq
  rw [← eq]
  exact at_right (miss_eq (Growth.run J A r).periods cover G vs) (miss_eq fs cover G vs)
    (miss_shift J fixed pair G pin _) (adjacent J A x m pair).order hi

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
