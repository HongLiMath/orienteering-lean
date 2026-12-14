import Orienteering.BitsInner

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}
open Calibration
variable {σ : Calibration.Choice} {mode : Mode}

theorem FlowSize.mono {C : Nat} {fee : V × V → Rat} {bs : List (Discount.Block V)}
    {qs : List (V × V)} (h : FlowSize b n k p j m I fee bs qs) (e : b ≤ C) :
    FlowSize C n k p j m I fee bs qs where
  values := fun i t q u => (h.values i t q u).mono e
  paths := fun i t q u => (h.paths i t q u).mono e
  residual := fun u => (h.residual u).mono e
  rounding := fun i t => (h.rounding i t).mono e

theorem LaneBounds.mono (hR : 0 < R) (h : LaneBounds b σ I x y hR mode) (e : b ≤ c) :
    LaneBounds c σ I x y hR mode := by
  intro item mem pair ok
  letI := item.asQuery.task.eq
  obtain ⟨s,t⟩ := h item mem pair ok
  exact ⟨fun q m => FlowSize.mono (s q m) e,fun q m => FlowSize.mono (t q m) e⟩

/-- The numerical bound holds simultaneously for all three subdivision
branches. The input bound b refers only to the original metric and
rewards, before subdivision or redirection. -/
theorem lane_uniform (σ : Calibration.Choice) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (b : Nat), Raw b I →
      ∀ x y R, R ∈ Grid.radii I → ∀ hR : 0 < R, ∀ mode,
        LaneBounds (C*(I.vertices.length+b+1)^d) σ I x y hR mode := by
  obtain ⟨C,d,h⟩ := Bivariate.uniform (f := laneBits σ) (lane_bits_poly σ)
  exact ⟨C,d,fun _ _ I b raw x y R mem hR mode =>
    (raw.lane σ x y mem hR mode).mono hR (h _ _)⟩

end Orienteering.Bits
