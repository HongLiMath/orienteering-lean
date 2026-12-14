import Orienteering.BinaryGeometryMask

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

def move (x : V) (test : V → Eval Bool) (v : V) :=
  let z := test v
  (⟨if z.out then v else x,z.work+4⟩ : Eval V)

theorem Checks.move (p : Checks c test A) (x v : V) :
    (Geometry.move x test v).out = retract x A v ∧ (Geometry.move x test v).work ≤ c+4 := by
  obtain ⟨e,t⟩ := p v
  simp only [Geometry.move,retract,e]
  exact ⟨trivial,Nat.add_le_add_right t _⟩

def focus (D : V → V → Eval Fraction) (x : V) (test : V → Eval Bool) (v z : V) :=
  let y := move x test v
  let a := move x test z
  let t := D y.out a.out
  (⟨t.out,y.work+a.work+t.work+4⟩ : Eval _)

def focusCost (c j : Nat) := (j+4)+(j+4)+c+4

theorem Distances.focus (d : Distances I k c D) (p : Checks j test A) (x : V) :
    Distances (focused I x A) k (focusCost c j) (Geometry.focus D x test) := by
  intro v z
  obtain ⟨e,t⟩ := p.move x v
  obtain ⟨h,j₀⟩ := p.move x z
  have r := d (retract x A v) (retract x A z)
  constructor
  · simp only [Geometry.focus,e,h]
    exact r.number
  · simp only [Geometry.focus,e,h]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t j₀) r.work) _

def project (r : V → Eval Fraction) (x : V) (test : V → Eval Bool) (v : V) :=
  let z := move x test v
  let t := r z.out
  (⟨t.out,z.work+t.work+4⟩ : Eval _)

def projectCost (c j : Nat) := j+4+c+4

theorem Positions.project (d : Positions f k c r) (p : Checks j test A) (x : V) :
    Positions (fun v => f (retract x A v)) k (projectCost c j)
      (Geometry.project r x test) := by
  intro v
  obtain ⟨e,t⟩ := p.move x v
  have y := d (retract x A v)
  constructor
  · simp only [Geometry.project,e]
    exact y.number
  · simp only [Geometry.project,e]
    exact Nat.add_le_add_right (Nat.add_le_add t y.work) _

end Geometry

end Orienteering.Binary
