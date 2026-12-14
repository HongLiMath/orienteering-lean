import Orienteering.BinaryGeometrySelect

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

def ownerCost (k : Nat) := findCost k+findCost k+4

theorem owner_spec (e : (L.past α).length ≤ k) (t : (L.past ω).length ≤ k) :
    Checks (ownerCost k) (enters k (L.past α) (L.past ω)) (assigned L α ω) := by
  intro x
  constructor
  · exact enters_eq ..
  · exact Nat.add_le_add (Nat.add_le_add (inList_work x e) (inList_work x t)) (by decide : 3 ≤ 4)

def fixed (k : Nat) (u : Guess V) (x : V) :=
  let v := inList k u.anchors x
  let y := inList k u.fine x
  (⟨v.out || y.out,v.work+y.work+4⟩ : Eval _)

def anchors (par : Parameters) (k : Nat) (vs : List V) (u : Guess V) :=
  choose (fixed (k+par.M+par.U) u) vs

def anchorsCost (par : Parameters) (k : Nat) := chooseCost k (ownerCost (k+par.M+par.U))

theorem anchors_spec (s : xs.length ≤ k) (z : Bounded par.M par.U guess) :
    (anchors par k xs guess).out = xs.filter guess.fixed ∧
      (anchors par k xs guess).work ≤ anchorsCost par k := by
  have l : guess.anchors.length ≤ k+par.M+par.U := Nat.le_trans z.1 (by omega)
  have r : guess.fine.length ≤ k+par.M+par.U := Nat.le_trans z.2.1 (Nat.le_add_left ..)
  apply choose_spec _ s
  intro x
  constructor
  · simp [fixed,inList_eq,Guess.fixed,Discount.Carve.active,Refine.mark]
  · exact Nat.add_le_add_right (Nat.add_le_add (inList_work x l) (inList_work x r)) _
end Geometry

end Orienteering.Binary
