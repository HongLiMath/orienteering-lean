import Orienteering.BinaryGeometryScale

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

def le (w : Nat) (a d : Eval Fraction) :=
  let t := atMost (w+1) a.out d.out
  (⟨t.out,a.work+d.work+t.work+4⟩ : Eval _)

def lt (w : Nat) (a d : Eval Fraction) :=
  let t := less (w+1) a.out d.out
  (⟨t.out,a.work+d.work+t.work+4⟩ : Eval _)

def cmpCost (w c j : Nat) := c+j+(lessCost (w+1)+2)+4

theorem Value.le (u : Value k c a x) (v : Value b j d y) (h : k ≤ w) (e : b ≤ w) :
    Test (cmpCost w c j) (Geometry.le w a d) (x ≤ y) := by
  constructor
  · simp only [Geometry.le]
    exact (u.number.mono h).le (v.number.mono e)
  · simp only [Geometry.le,cmpCost,atMost,less_work]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add u.work v.work) _) _

theorem Value.lt (u : Value k c a x) (v : Value b j d y) (h : k ≤ w) (e : b ≤ w) :
    Test (cmpCost w c j) (Geometry.lt w a d) (x < y) := by
  constructor
  · simp only [Geometry.lt]
    exact (u.number.mono h).lt (v.number.mono e)
  · simp only [Geometry.lt,cmpCost,less_work]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add u.work v.work)
      (Nat.le_add_right ..)) _

def Distances (I : Instance V) (k c : Nat) (D : V → V → Eval Fraction) :=
  ∀ u v, Value k c (D u v) (I.d u v)

def Positions (f : V → Rat) (k c : Nat) (r : V → Eval Fraction) :=
  ∀ v, Value k c (r v) (f v)

def read (T : Tables V) (k : Nat) (x y : V) := lookup k (x,y) T.dist

theorem read_spec (h : Data k T I B) : Distances I k (readCost k) (read T k) :=
  fun x y => ⟨h.dist_holds x y,h.dist_work ..⟩

end Geometry

end Orienteering.Binary
