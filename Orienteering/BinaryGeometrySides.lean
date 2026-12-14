import Orienteering.BinaryGeometryPermit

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
variable {guess : Guess V} {owners : V → Eval Bool}
open Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation (Request prepareItem)

def low (w : Nat) (r : V → Eval Fraction) (a : Eval Fraction) (x z v : V) :=
  if z = x then (⟨decide (v = x),2*(w+1)⟩ : Eval _)
  else
    let y := left w r a z v
    ⟨y.out,y.work+2*(w+1)⟩

def high (w : Nat) (r : V → Eval Fraction) (a : Eval Fraction) (y z v : V) :=
  if z = y then (⟨decide (v = y),2*(w+1)⟩ : Eval _)
  else
    let x := right w r a z v
    ⟨x.out,x.work+2*(w+1)⟩

def sideCost (w c j : Nat) := bandCost w c j+2*(w+1)

theorem Positions.low (p : Positions f k c r) (v : Value k j a β)
    (l : bandWidth k ≤ w) (x y : V) (e : V × V) :
    Checks (sideCost w c j) (Geometry.low w r a x e.1) (Boundary.slot f x y β e).low := by
  intro u
  simp only [Geometry.low,Boundary.slot]
  split
  · exact ⟨rfl,Nat.le_add_left ..⟩
  have t := p.left v l e.1 u
  exact ⟨t.eq,Nat.add_le_add_right t.work _⟩

theorem Positions.high (p : Positions f k c r) (v : Value k j a β)
    (l : bandWidth k ≤ w) (x y : V) (e : V × V) :
    Checks (sideCost w c j) (Geometry.high w r a y e.2) (Boundary.slot f x y β e).high := by
  intro u
  simp only [Geometry.high,Boundary.slot]
  split
  · exact ⟨rfl,Nat.le_add_left ..⟩
  have t := p.right v l e.2 u
  have h : (f e.2 - 5*β ≤ f u) ↔ (-f u ≤ -f e.2 + 5*β) := by grind
  exact ⟨Bool.eq_iff_iff.mpr (t.truth.trans (h.trans decide_eq_true_iff.symm)),
    Nat.add_le_add_right t.work _⟩
end Geometry

end Orienteering.Binary
