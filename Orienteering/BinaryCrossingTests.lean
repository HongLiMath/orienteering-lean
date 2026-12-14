import Orienteering.BinaryBandTests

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

def near (w : Nat) (r : V → Eval Fraction) (a : Eval Fraction) (z v : V) :=
  let l := left w r a z v
  let u := right w r a z v
  (⟨u.out && l.out,u.work+l.work+4⟩ : Eval _)

def allowed (w : Nat) (r : V → Eval Fraction) (a : Eval Fraction) (z : V) (e : V × V) :=
  let x := left w r a z e.1
  let y := left w r a z e.2
  let u := right w r a z e.1
  let v := right w r a z e.2
  (⟨(x.out && y.out) || (u.out && v.out),x.work+y.work+u.work+v.work+8⟩ : Eval _)

def nearCost (w c j : Nat) := 2*bandCost w c j+4
def allowedCost (w c j : Nat) := 4*bandCost w c j+8

theorem Positions.near (p : Positions f k c r) (d : Value k j a β)
    (l : bandWidth k ≤ w) (z v : V) :
    (Geometry.near w r a z v).out = Boundary.close f z β v ∧
      (Geometry.near w r a z v).work ≤ nearCost w c j := by
  have m := p.left d l z v
  have h := p.right d l z v
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [Geometry.near,Boundary.close,Bool.and_eq_true,h.truth,m.truth,decide_eq_true_eq]
  · have u := m.work
    have y := h.work
    simp only [Geometry.near,nearCost]
    omega

theorem Positions.allowed (p : Positions f k c r) (d : Value k j a β)
    (l : bandWidth k ≤ w) (z : V) (e : V × V) :
    (Geometry.allowed w r a z e).out = Boundary.allowed f z β e ∧
      (Geometry.allowed w r a z e).work ≤ allowedCost w c j := by
  have m := p.left d l z e.1
  have h := p.left d l z e.2
  have b := p.right d l z e.1
  have v := p.right d l z e.2
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [Geometry.allowed,Boundary.allowed,Bool.or_eq_true,Bool.and_eq_true,
      h.truth,m.truth,b.truth,v.truth,decide_eq_true_eq]
  · have u := m.work
    have y := h.work
    have a₁ := b.work
    have b₁ := v.work
    simp only [Geometry.allowed,allowedCost]
    omega

end Geometry

end Orienteering.Binary
