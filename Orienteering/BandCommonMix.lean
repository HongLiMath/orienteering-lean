import Orienteering.BandCommonWalk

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

/-- Only the inequalities are averaged. Both are valid for w. -/
theorem combine {a b c g h w l e u f v : Rat}
    (lo : u < v) (hi : v ≤ f)
    (left : w ≤ a + b + h - 4*l*(v-u))
    (right : w ≤ a + c + 4*l*(f-v) + e) (base : a+g ≤ 0) :
    (f-u)*(w+g) ≤ (f-v)*(b+h)+(v-u)*(c+e) := by
  have p := Rat.mul_le_mul_of_nonneg_left left (show 0 ≤ f-v by grind)
  have q := Rat.mul_le_mul_of_nonneg_left right (show 0 ≤ v-u by grind)
  have r := Rat.mul_le_mul_of_nonneg_left base (show 0 ≤ f-u by grind)
  grind

theorem cancel {a b c h w l e u f v : Rat}
    (lo : u < v) (hi : v ≤ f)
    (left : w ≤ a + b + h - 4*l*(v-u))
    (right : w ≤ a + c + 4*l*(f-v) + e) :
    (f-u)*(w-a) ≤ (f-v)*(b+h)+(v-u)*(c+e) := by
  have h := combine (g:= -a) lo hi left right (by grind)
  simpa only [Rat.sub_eq_add_neg] using h

private theorem normal {h a b c d f k l : Rat} :
    4*(a+l*(k-b))+ (h-4*f-4*d+2*c) = 2*(h+2*(a+l*(k-b)-d-f))-h+2*c := by grind

theorem baseline (J : Instance V) (x y : V) (A M : V → Bool)
    (ds : Pairs V) (m : Nat) (l k : Rat) (vs : List V) (c : Rat) :
    let H := rowArcs J x A M ds m l
    let fs := (Growth.run J A l).periods
    base J x y A l k + bill J fs H vs c =
    2*line J x y A M ds m l vs k - total (metric J) H + 2*c :=
  normal

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
