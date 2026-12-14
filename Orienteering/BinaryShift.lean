import Orienteering.BinaryPotential

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}



variable {f : Label V}

def shiftArc (T : Tables V) (k w : Nat) (s t : V) (ps : List (Port V))
    (sink i j : Nat) (f : Label V) :=
  let x := potential T k w s t ps i f.src
  let y := potential T k w s t ps i f.dst
  let r := radd (w+1) f.fee x.out
  let u := rsub (w+1) r.out y.out
  let label := {f with
    src := RouteTable.code sink i j f.src
    dst := RouteTable.code sink i j f.dst
    fee := u.out}
  (⟨label,x.work+y.work+r.work+u.work+32*(sink+i+j+1)⟩ : Eval _)

def shiftCost (k w m : Nat) :=
  potentialCost k w m + potentialCost k w m + addCost (w+1) + (addCost (w+1)+2)
    + 32*(m+m+m+1)

theorem Data.shift_correct (h : Data k T I B) (s t : V) (ps : List (Port V))
    (sink i j : Nat) (a : Labelled b f e) (l : shiftedBits k b ≤ w) :
    Labelled w (shiftArc T k w s t ps sink i j f).out
      (RouteTable.shift I s (labels I s t ps) sink i j e) := by
  unfold shiftedBits at l
  have h₁ := h.potential_holds s t ps i e.src (by omega : k+k+1 ≤ w)
  have h₂ := h.potential_holds s t ps i e.dst (by omega : k+k+1 ≤ w)
  simp only [shiftArc,RouteTable.shift,a.src,a.dst]
  exact ⟨rfl,rfl,a.emit,a.credit.mono (by omega),
    ((a.fee.add h₁ (by omega : b+(k+k+1)+1 ≤ w)).sub h₂ l).mono l⟩

theorem Data.shift_work (h : Data k T I B) (s t : V) (f : Label V)
    {sink : Nat} (w : Nat) (a : ps.length ≤ m) (d : sink ≤ m)
    (u : i ≤ m) (v : j ≤ m) :
    (shiftArc T k w s t ps sink i j f).work ≤ shiftCost k w m := by
  have xy := Nat.add_le_add (h.potential_work s t i f.src w a) (h.potential_work s t i f.dst w a)
  have z := Nat.mul_le_mul_left 32 (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add d u) v) 1)
  simp only [shiftArc,shiftCost]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add xy (radd_work ..)) (rsub_work ..)) z

end Orienteering.Binary
