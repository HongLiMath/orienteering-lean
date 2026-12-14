import Orienteering.BitsLarge

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}

open Growth.Completion.Restricted.Series
open Loops.Accuracy (extent stepSize times)
variable {cfg : Landmarks.Config} {guess : Landmarks.Guess V} {A : V → Bool}
open Calibration
variable {σ : Calibration.Choice}

/-- The only flow calls in makeFour are the groups in each request
and the individual demands in each landmark pass. Both bounds are
uniform in the radius, pivot, mode, price pair and guess. -/
def AllFlows (B : Nat) (σ : Calibration.Choice) (I : Instance V) :=
  ∀ x y R, R ∈ Grid.radii I → ∀ hR : 0 < R,
    LargeBounds B I x R (Landmarks.settingFor breadth (level σ) R) ∧
    ∀ u : Mode, LaneBounds B σ I x y hR u

def flowEnvelope (σ : Calibration.Choice) (N b : Nat) :=
  largeBits breadth (level σ) N b + laneBits σ N b

theorem flow_envelope_poly (σ : Calibration.Choice) : Bivariate (flowEnvelope σ) :=
  fun a t => (large_bits_poly breadth (level σ) a t).plus (lane_bits_poly σ a t)

theorem Raw.all_flows (h : Raw b I) (σ : Calibration.Choice)
    (le : flowEnvelope σ I.vertices.length b ≤ c) : AllFlows c σ I := by
  intro x y R mem pos
  unfold flowEnvelope at le
  exact ⟨(h.large x mem breadth (level σ)).mono (Nat.le_trans (Nat.le_add_right ..) le),
    fun u => (h.lane σ x y mem pos u).mono pos (Nat.le_trans (Nat.le_add_left ..) le)⟩

theorem uniform_flows (σ : Calibration.Choice) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (b : Nat), Raw b I →
      AllFlows (C*(I.vertices.length+b+1)^d) σ I := by
  obtain ⟨C,d,u⟩ := Bivariate.uniform (f := flowEnvelope σ) (flow_envelope_poly σ)
  exact ⟨C,d,fun _ _ _ _ h => h.all_flows σ (u _ _)⟩

end Orienteering.Bits
