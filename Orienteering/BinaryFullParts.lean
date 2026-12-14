import Orienteering.BinaryMarkedFromRadius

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

/-- Well-formedness of the two binary tables. All evidence is erased. -/
def Sources (T : Tables V) (S : Refined V) (n k : Nat) : Prop :=
  ∃ I B, Data k T I B ∧ SubData k S I ∧ I.vertices.length = n

structure Prepared (T : Tables V) (S : Refined V) (n k : Nat) (s t : V) (p : Fraction) : Prop where
  land : Marked.Input breadth (level Calibration.choice) T k n s t p
  lanes : ∀ j, Lanes.Ready Calibration.choice S k n s t p j

theorem prepared (z : Sources T S n k) (s t x y : V)
    (positive : (less (k+1) zero (lookup k (x,y) T.dist).out).out = true) :
    Prepared T S n k s t (lookup k (x,y) T.dist).out := by
  obtain ⟨I,B,d,f,rfl⟩ := z
  have h := d.dist_holds x y
  have pos := ((Holds.zero k).lt h).mp positive
  exact ⟨Marked.input_spec _ _ d h s t, fun j =>
    Lanes.ready (σ:=Calibration.choice) f h s t j pos⟩

def parts (T : Tables V) (S : Refined V) (n k : Nat) (s t : V) (p : Fraction)
    (ok : Prepared T S n k s t p) :=
  let a := Marked.run breadth (level Calibration.choice) T k n s t p ok.land
  let b := Lanes.three Calibration.choice S k n s t p ok.lanes
  (⟨Parts.mk a.out b.out,a.work+b.work+8⟩ : Eval _)

def partsCost (n k : Nat) :=
  Marked.runCost breadth (level Calibration.choice) n k+Lanes.threeCost Calibration.choice n k+8

theorem parts_spec (d : Data k T I B) (f : SubData k S I) (h : Holds k p R) (pos : 0 < R)
    (ok : Prepared T S I.vertices.length k s t p) :
    let z := parts T S I.vertices.length k s t p ok
    z.out = partsFor Calibration.choice I s t pos ∧ z.work ≤ partsCost I.vertices.length k := by
  obtain ⟨a,w⟩ := Marked.run_spec _ _ d h s t pos ok.land
  obtain ⟨c,v⟩ := Lanes.three_spec (σ:=Calibration.choice) f h s t pos ok.lanes
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add w v) _⟩
  dsimp only [parts]
  rw [a,c]
  rfl

theorem parts_poly : Bivariate partsCost := by
  intro n k pn pk
  exact (((Marked.run_poly breadth (level Calibration.choice) pn pk).plus
    (Lanes.three_poly Calibration.choice pn pk)).plus (Poly.constant 8))

end Complete

end Orienteering.Binary
