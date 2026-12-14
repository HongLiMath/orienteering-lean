import Orienteering.BinaryGeometryCompare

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

def bandWidth (k : Nat) := k+(5+k)+1

def left (w : Nat) (r : V → Eval Fraction) (a : Eval Fraction) (z v : V) :=
  le w (r v) (plus w (r z) (times w 5 a))

def right (w : Nat) (r : V → Eval Fraction) (a : Eval Fraction) (z v : V) :=
  le w (sub w (r z) (times w 5 a)) (r v)

def bandCost (w c j : Nat) :=
  cmpCost w c (sumCost w c (timesCost w j))

theorem Positions.left (p : Positions f k c r) (d : Value k j a β)
    (l : bandWidth k ≤ w) (z v : V) :
    Test (bandCost w c j) (Geometry.left w r a z v) (f v ≤ f z + 5*β) := by
  unfold bandWidth at l
  have h := d.times (Nat.le_refl 5) (show 5+k ≤ w by omega)
  have e := (p z).plus h l
  exact (p v).le e (by omega) l

theorem Positions.right (p : Positions f k c r) (d : Value k j a β)
    (l : bandWidth k ≤ w) (z v : V) :
    Test (bandCost w c j) (Geometry.right w r a z v) (f z - 5*β ≤ f v) := by
  unfold bandWidth at l
  have h := d.times (Nat.le_refl 5) (show 5+k ≤ w by omega)
  have e := (p z).sub h l
  have y := e.le (p v) l (show k ≤ w by omega)
  rw [cmpCost,Nat.add_comm (sumCost ..) c] at y
  exact y

end Geometry

end Orienteering.Binary
