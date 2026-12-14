import Orienteering.BinaryCrossingList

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

def redirect (D : V → V → Eval Fraction) (w : Nat) (r : V → Eval Fraction)
    (a : Eval Fraction) (vs : List V) (z x y : V) :=
  let t := allowed w r a z (x,y)
  let b := gate D w r a vs z x y
  let p := via D w x y b.out
  let d := D x y
  (⟨if t.out then d.out else p.out,t.work+b.work+p.work+d.work+8⟩ : Eval _)

def redirectCost (w c j t n : Nat) :=
  allowedCost w j t+gateCost w c j t n+sumCost w c c+c+8

theorem Distances.redirect (d : Distances I k c D) (p : Positions f b j r) (u : Value b t a β)
    (l : k+k+1 ≤ w) (h : bandWidth b ≤ w) (s : I.vertices.length ≤ n)
    (nn : 0 ≤ β) (z : V) :
    Distances (Boundary.metricAt I f z β nn) (k+k+1) (redirectCost w c j t n)
      (Geometry.redirect D w r a I.vertices z) := by
  intro x y
  obtain ⟨e,v⟩ := p.allowed u h z (x,y)
  obtain ⟨eq,g⟩ := d.gate p u l h s z x y
  have q := d.via l x y (Boundary.gate I f z β x y)
  constructor
  · change Holds _ _ (Boundary.distance I f z β x y)
    simp only [Geometry.redirect,e,eq,Boundary.distance]
    split
    · exact (d x y).number.mono (by omega)
    · exact q.number
  · simp only [Geometry.redirect,eq]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add v g) q.work) (d x y).work) _

end Geometry

end Orienteering.Binary
