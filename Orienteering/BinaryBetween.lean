import Orienteering.BinaryShift

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}


def moveNet (T : Tables V) (k w : Nat) (s t : V) (ps : List (Port V))
    (Z : Net V) (i j : Nat) :=
  let a := visit (shiftArc T k w s t ps Z.sink i j) Z.arcs
  (⟨Net.mk (Z.sink+2) a.out,a.work+4⟩ : Eval _)

def moveCost (k w m : Nat) := visitCost m (shiftCost k w m) + 4

theorem Data.move_spec (h : Data k T I B) (s t : V) (a : NetworkCopy b Z net)
    (f : FitsSize net m) (len : ps.length ≤ m) (x : i ≤ m) (y : j ≤ m)
    (l : shiftedBits k b ≤ w) :
    NetworkCopy w (moveNet T k w s t ps Z i j).out
      (RouteTable.between I s (labels I s t ps) net i j) ∧
    (moveNet T k w s t ps Z i j).work ≤ moveCost k w m := by
  have u (p : Label V) (e : DP.Arc V) (r : Labelled b p e) :
      Labelled w (shiftArc T k w s t ps Z.sink i j p).out
        (RouteTable.shift I s (labels I s t ps) net.sink i j e) ∧
      (shiftArc T k w s t ps Z.sink i j p).work ≤ shiftCost k w m := by
    rw [a.sink]
    exact ⟨h.shift_correct _ _ _ _ _ _ r l, h.shift_work _ _ p w len f.sink x y⟩
  obtain ⟨p,c⟩ := visit_spec (f := shiftArc T k w s t ps Z.sink i j)
    (g := RouteTable.shift I s (labels I s t ps) net.sink i j)
    (Q := Labelled w) a.arcs u f.arcs
  exact ⟨⟨congrArg (·+2) a.sink,p⟩,Nat.add_le_add_right c 4⟩

end Orienteering.Binary
