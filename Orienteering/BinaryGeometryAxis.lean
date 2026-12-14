import Orienteering.BinaryGeometryTrim

namespace Orienteering.Binary

namespace Geometry
open Bits Growth
open Discount.Carve.Band
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k n m b c j i l w h s t u v : Nat} {V : Type}
    {T : Tables V} {I : Instance V} {B x y g β : Rat} {p q : Fraction}
    {a d : Eval Fraction} {z : Eval Bool} {P : Prop}
    {xs ys : List V} {e : V × V} {A : V → Bool}
    {D : V → V → Eval Fraction} {r : V → Eval Fraction} {f : V → Rat}
open Growth.Completion.Restricted.Series.Loops (focused retract)
variable {test : V → Eval Bool} {o x₀ y₀ : V} {par : Parameters}

def axisAt (D : V → V → Eval Fraction) (o x : V) (test : V → Eval Bool) :=
  project (D o) x test

theorem Distances.axisAt (p : Distances I k c D) (z : Checks j test A) (o x : V) :
    Positions (axis I o x A) k (projectCost c j) (Geometry.axisAt D o x test) :=
  (show Positions (I.d o) k c (D o) from p o).project z x

def usable (D : V → V → Eval Fraction) (w n : Nat) (o x : V) (test : V → Eval Bool)
    (a : Eval Fraction) (xs : List V) :=
  mask (focus D x test) w n (axisAt D o x test) a xs

def usableCost (w c j t m : Nat) := maskCost w (focusCost c j) (projectCost c j) t m

theorem Distances.usable (p : Distances I k c D) (z : Checks j test A) (v : Value k t a β)
    (s : I.vertices.length ≤ n) (l : outerWidth k n ≤ w) (e : bandWidth k ≤ w)
    (num : xs.length ≤ m) (o x : V) :
    Checks (usableCost w c j t m)
      (Geometry.usable D w I.vertices.length o x test a xs) (available I o x xs β A) :=
  mask_spec (p.focus z x) (p.axisAt z o x) v s l e num

def coordinate (D : V → V → Eval Fraction) (w n : Nat) (o x : V) (test : V → Eval Bool)
    (a : Eval Fraction) (xs : List V) :=
  project (axisAt D o x test) x (usable D w n o x test a xs)

def coordCost (w c j t m : Nat) := projectCost (projectCost c j) (usableCost w c j t m)

theorem Distances.coordinate (p : Distances I k c D) (z : Checks j test A) (v : Value k t a β)
    (s : I.vertices.length ≤ n) (l : outerWidth k n ≤ w) (e : bandWidth k ≤ w)
    (num : xs.length ≤ m) (o x : V) :
    Positions (coord I o x xs β A) k (coordCost w c j t m)
      (Geometry.coordinate D w I.vertices.length o x test a xs) :=
  (p.axisAt z o x).project (p.usable z v s l e num o x) x
end Geometry

end Orienteering.Binary
