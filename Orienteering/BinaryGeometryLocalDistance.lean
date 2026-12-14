import Orienteering.BinaryGeometryRestore

namespace Orienteering.Binary

namespace Geometry
open Bits Growth
open Discount.Carve.Band
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k n m b c j i l w h s t u v : Nat} {V : Type} [DecidableEq V]
    {T : Tables V} {I : Instance V} {B x y g β : Rat} {p q : Fraction}
    {a d : Eval Fraction} {z : Eval Bool} {P : Prop}
    {xs ys : List V} {e : V × V} {A : V → Bool}
    {D : V → V → Eval Fraction} {r : V → Eval Fraction} {f : V → Rat}
open Growth.Completion.Restricted.Series.Loops (focused retract)
variable {test : V → Eval Bool} {o x₀ y₀ : V} {par : Parameters}
variable {L : DP.Labels V} {test₀ : V → Eval Bool} {A₀ : V → Bool} {α ω : Nat}

def localDistance (D : V → V → Eval Fraction) (w : Nat) (vs : List V) (o x : V)
    (test : V → Eval Bool) (a : Eval Fraction) (xs : List V) :=
  let bits := usable D w vs.length o x test a xs
  let d := focus (focus D x test) x bits
  impose d w (coordinate D w vs.length o x test a xs) a vs xs

def localCost (w c j t n m : Nat) :=
  let i := usableCost w c j t m
  let u := focusCost (focusCost c j) i
  imposeCost w u (coordCost w c j t m) t n m

theorem Distances.localDistance (p : Distances I k c D) (z : Checks j test A) (v : Value k t a β)
    (s : I.vertices.length ≤ n) (l : outerWidth k n ≤ w) (e : bandWidth k ≤ w)
    (u : distanceWidth k m ≤ w) (num : xs.length ≤ m) (o x : V) (nn : 0 ≤ β)
    (L : DP.Labels V) (α ω : Nat) :
    Distances (localMetric I L α ω o x xs β nn A)
      (distanceWidth k m) (localCost w c j t n m)
      (Geometry.localDistance D w I.vertices o x test a xs) := by
  have b := p.usable z v s l e num o x
  have f : Distances (baseMetric I L α ω x A) k (focusCost c j) (Geometry.focus D x test) :=
    p.focus z x
  have r := p.coordinate z v s l e num o x
  exact (f.focus b x).impose r v u e s nn num
end Geometry

end Orienteering.Binary
