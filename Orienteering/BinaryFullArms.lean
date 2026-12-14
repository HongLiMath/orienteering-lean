import Orienteering.BinaryFullBatch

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

def arm (T : Tables V) (S : Refined V) (n k : Nat) (ok : Sources T S n k) (s t : V) :=
  let r := visit (batch T S n k ok s t) (pairs T.vertices)
  (⟨r.out,r.work+16*(n+1)*(n+1)⟩ : Eval _)

def armCost (n k : Nat) := visitCost (n*n) (batchCost n k)+16*(n+1)*(n+1)

theorem arm_spec (d : Data k T I B) (f : SubData k S I) (ok : Sources T S I.vertices.length k)
    (s t : V) :
    let z := arm T S I.vertices.length k ok s t
    z.out = batches Calibration.choice I s t ∧ z.work ≤ armCost I.vertices.length k := by
  have e := batch_spec d f ok s t
  have l : (pairs I.vertices).length ≤ I.vertices.length*I.vertices.length :=
    Nat.le_of_eq (pair_count ..)
  have w := visit_work (f:=batch T S I.vertices.length k ok s t) (fun x _ => (e x).2) l
  have a : (fun xy => (batch T S I.vertices.length k ok s t xy).out) =
      (fun xy : V × V => batchFor Calibration.choice I s t xy.1 xy.2) :=
    funext fun xy => (e xy).1
  simp only [arm,d.vertices,visit_out,a,batches]
  exact ⟨trivial,Nat.add_le_add_right w _⟩

def atVertex (T : Tables V) (S : Refined V) (n k : Nat) (ok : Sources T S n k)
    (s t u : V) :=
  let x := arm T S n k ok s u
  let y := arm T S n k ok u t
  (⟨BatchPair.mk u x.out y.out,x.work+y.work+6⟩ : Eval _)

def vertexCost (n k : Nat) := armCost n k+armCost n k+6

theorem vertex_spec (d : Data k T I B) (f : SubData k S I) (ok : Sources T S I.vertices.length k)
    (s t u : V) :
    let z := atVertex T S I.vertices.length k ok s t u
    z.out = BatchPair.mk u (batches Calibration.choice I s u) (batches Calibration.choice I u t) ∧
      z.work ≤ vertexCost I.vertices.length k := by
  obtain ⟨a,w⟩ := arm_spec d f ok s u
  obtain ⟨e,v⟩ := arm_spec d f ok u t
  simp only [atVertex,a,e]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add w v) _⟩

end Complete

end Orienteering.Binary
