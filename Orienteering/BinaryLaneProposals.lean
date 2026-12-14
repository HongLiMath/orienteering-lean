import Orienteering.BinaryLaneThree

namespace Orienteering.Binary

namespace Lanes
open Bits Geometry Refine
open Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
open Calibration
variable {k b w n : Nat} {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
    {R B : Rat} {p : Fraction} {σ : Calibration.Choice} {mode : Mode}
    {S : Tables (Node V (stepsize σ))}

/-- Given a subdivision table and the binary distance chosen for R,
compute every proposal of the three strip constructions. -/
theorem run_from_radius (σ : Calibration.Choice) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V)
      (S : Tables (Node V (stepsize σ))) (k : Nat) (p : Fraction) (R : Rat)
      (s t : V) (pos : 0 < R)
      (a : Data (subWidth (stepsize σ) I.vertices.length k) S (subdivide I (stepsize σ)) 0)
      (h : Holds k p R),
      let z := three σ S k I.vertices.length s t p (fun j => ready a h s t j pos)
      z.out = laneOffers σ I s t pos ∧ z.work ≤ C*(I.vertices.length+k+1)^d := by
  obtain ⟨C,d,r⟩ := Bivariate.uniform (three_poly σ)
  refine ⟨C,d,?_⟩
  intro V dec I S k p R s t pos a h
  obtain ⟨e,c⟩ := three_spec (σ := σ) a h s t pos (fun j => ready a h s t j pos)
  exact ⟨e,Nat.le_trans c (r _ _)⟩

end Lanes

end Orienteering.Binary
