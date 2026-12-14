import Orienteering.BinaryFullGenerate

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

/-- A binary instance comes with the width parameter used to encode
its numbers. No list of candidate routes is part of this interface. -/
def Encoded (T : Tables V) (k : Nat) : Prop := ∃ I B, Data k T I B

theorem sources (ok : Encoded T k) :
    Sources T (subdivideData T k (stepsize Calibration.choice)).out T.vertices.length k := by
  obtain ⟨I,B,h⟩ := ok
  exact ⟨I,B,h,(h.subdivide_data _).1,congrArg List.length h.vertices.symm⟩

def solve (T : Tables V) (k : Nat) (s t : V) (ok : Encoded T k) :=
  let u := subdivideData T k (stepsize Calibration.choice)
  let ps := generate T u.out T.vertices.length k (sources ok) s t
  let z := reduceBatches T u.out k s t ps.out
  (⟨z.out,u.work+ps.work+z.work+16*(k+1)⟩ : Eval _)

def fullCost (n b : Nat) :=
  let k := n+b
  subdivisionCost (stepsize Calibration.choice) n k+generateCost n k+fromBatchCost n b+16*(k+1)

theorem full_poly : Bivariate fullCost := by
  intro n b pn pb
  let k := pn.plus pb
  exact (((subdivision_cost_poly _ pn k).plus (generate_poly pn k)).plus
    (from_batch_poly pn pb)).plus ((Poly.constant 16).times (k.plus (Poly.constant 1)))

def run (I : Instance V) (s t : V) (B : Rat) :=
  let k := inputLength I B
  solve (tables I B k) k s t ⟨I,B,original_tables I B⟩

theorem run_spec (I : Instance V) (s t : V) (B : Rat) :
    let z := run I s t B
    z.out = (approximate I s t B).out ∧
      z.work ≤ fullCost I.vertices.length (Bits.tally (Bits.numbers I B)) := by
  let k := inputLength I B
  let T := tables I B k
  have h := original_tables I B
  have ok : Encoded T k := ⟨I,B,h⟩
  obtain ⟨d,c⟩ := h.subdivide_data (stepsize Calibration.choice)
  obtain ⟨e,w⟩ := generate_spec h d (sources ok) s t
  obtain ⟨a,y⟩ := SubData.reduce_spec (B:=B) d s t
  let u := subdivideData T k (stepsize Calibration.choice)
  let r := generate T u.out I.vertices.length k (sources ok) s t
  change (reduceBatches T u.out k s t r.out).out = _ ∧
    u.work+r.work+(reduceBatches T u.out k s t r.out).work+16*(k+1) ≤ _
  have eq : r.out = allBatches I s t (pivots I s t) := e
  rw [eq]
  exact ⟨a,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c w) y) _⟩

end Complete

end Orienteering.Binary
