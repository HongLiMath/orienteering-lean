import Orienteering.BinaryFullParts

namespace Orienteering.Binary

namespace Complete
open Bits Refine
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
open Calibration (stepsize breadth level)
variable {k n m b : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B R : Rat} {p : Fraction}
    {S : Refined V} {s t x y : V}

def batch (T : Tables V) (S : Refined V) (n k : Nat) (ok : Sources T S n k)
    (s t : V) (xy : V × V) :=
  let r := lookup k xy T.dist
  let test := less (k+1) zero r.out
  let z := if pos : test.out = true then
      parts T S n k s t r.out (prepared ok s t xy.1 xy.2 pos)
    else (⟨⟨⟨[],[],[]⟩,fun _ => ⟨[],[],[]⟩⟩,1⟩ : Eval (Parts Calibration.choice V))
  (⟨Batch.mk xy.1 xy.2 z.out,r.work+test.work+z.work+8⟩ : Eval _)

def batchCost (n k : Nat) := readCost k+lessCost (k+1)+(partsCost n k+1)+8

theorem batch_spec (d : Data k T I B) (f : SubData k S I) (ok : Sources T S I.vertices.length k)
    (s t : V) (xy : V × V) :
    let z := batch T S I.vertices.length k ok s t xy
    z.out = batchFor Calibration.choice I s t xy.1 xy.2 ∧ z.work ≤ batchCost I.vertices.length k := by
  obtain ⟨x,y⟩ := xy
  have h := d.dist_holds x y
  have a := (Holds.zero k).lt h
  have l := Nat.add_le_add_right (d.dist_work x y) (lessCost (k+1))
  by_cases pos : 0 < I.d x y
  · have m := a.mpr pos
    obtain ⟨e,w⟩ := parts_spec d f h pos (prepared ok s t x y m)
    simp only [batch,batchFor,dif_pos pos,dif_pos m,less_work,e]
    exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add l (Nat.le_succ_of_le w)) _⟩
  · simp only [batch,batchFor,dif_neg pos,dif_neg (mt a.mp pos),less_work]
    exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add l (Nat.le_add_left ..)) _⟩

end Complete

end Orienteering.Binary
