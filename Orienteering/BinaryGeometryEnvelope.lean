import Orienteering.BinaryGeometryScan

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

def outerWidth (k n : Nat) := n+(12+(131072+k))
def outerCost (w j : Nat) := timesCost w (timesCost w (timesCost w j))

def outer (w n : Nat) (a : Eval Fraction) :=
  times w n (times w 12 (times w 131072 a))

theorem outer_value (v : Value k j a β) (s : I.vertices.length ≤ n)
    (l : outerWidth k n ≤ w) :
    Value (outerWidth k n) (outerCost w j) (outer w I.vertices.length a) (Boundary.envelope I β) := by
  unfold outerWidth at l
  have z := v.times (Nat.le_refl 131072) (show 131072+k ≤ w by omega)
  have u := z.times (Nat.le_refl 12) (show 12+(131072+k) ≤ w by omega)
  exact u.times s l

def within (D : V → V → Eval Fraction) (w n : Nat) (a : Eval Fraction) (x y : V) :=
  le w (D x y) (outer w n a)

def withinCost (w c j : Nat) := cmpCost w c (outerCost w j)

theorem Distances.within (p : Distances I k c D) (v : Value k j a β)
    (s : I.vertices.length ≤ n) (l : outerWidth k n ≤ w) (x y : V) :
    Test (withinCost w c j) (Geometry.within D w I.vertices.length a x y)
      (I.d x y ≤ Boundary.envelope I β) :=
  (p x y).le (outer_value v s l) (by unfold outerWidth at l;omega) l

end Geometry

end Orienteering.Binary
