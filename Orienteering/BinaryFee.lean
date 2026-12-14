import Orienteering.BinaryMarch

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

variable {xs ys : List V} {o : Proposal V} {L : DP.Labels V}
    {j₀ : Nat} {offs : List (Proposal V)}


def walkWidth (k m : Nat) := (k+1)*m+radiusBits k+(1+radiusBits k)+1

def fee (T : Tables V) (k w : Nat) (s x y z : V) (vs : List V) :=
  let d := march T k w x y vs
  let a := lookup k (s,x) T.dist
  let b := lookup k (s,y) T.dist
  let u := radd (w+1) d.out a.out
  let v := rsub (w+1) u.out b.out
  let c := step T k w s y z
  let t := rmul (w+1) (input 1 2) c.out
  let r := radd (w+1) v.out t.out
  (⟨r.out,d.work+a.work+b.work+u.work+v.work+c.work+t.work+r.work+24⟩ : Eval _)

def feeCost (k w m : Nat) :=
  marchCost k w m + readCost k + readCost k + addCost (w+1) + (addCost (w+1)+2)
    + stepCost k w + mulCost (w+1) + addCost (w+1) + 24

theorem Data.fee_holds (h : Data k T I B) (s x y z : V)
    (len : xs.length ≤ m) (l : walkWidth k m ≤ w) :
    Holds (walkWidth k m) (fee T k w s x y z xs).out
      (Orienteering.length I x y xs + I.d s x - I.d s y + 2*Grid.step I s y z) := by
  have u := Nat.mul_le_mul_left (k+1) len
  unfold walkWidth radiusBits at l
  have d := h.march_holds x y (by omega : (k+1)*xs.length+k ≤ w)
  have a := d.add (h.dist_holds s x) (by omega : (k+1)*xs.length+k+k+1 ≤ w)
  have b := a.sub (h.dist_holds s y) (by omega : (k+1)*xs.length+k+k+1+k+1 ≤ w)
  have r : 1+radiusBits k ≤ w := by unfold radiusBits; omega
  have c := h.step_holds (Nat.le_trans (Nat.le_add_left ..) r) s y z
  have t := (Holds.of_input Size.two).mul c r
  have q : (k+1)*xs.length+k+k+1+k+1+(1+radiusBits k)+1 ≤ walkWidth k m := by
    unfold walkWidth radiusBits; omega
  exact (b.add t (Nat.le_trans q l)).mono q

theorem Data.fee_work (h : Data k T I B) (s x y z : V) (w : Nat)
    (len : xs.length ≤ m) : (fee T k w s x y z xs).work ≤ feeCost k w m := by
  have a := Nat.add_le_add (Nat.add_le_add (h.march_work x y w len) (h.dist_work s x))
    (h.dist_work s y)
  simp only [fee,feeCost]
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add a (radd_work ..)) (rsub_work ..))
      (h.step_work w s y z)) (rmul_work ..)) (radd_work ..)) _

end Orienteering.Binary
