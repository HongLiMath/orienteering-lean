import Orienteering.BitsInputLength
import Orienteering.BitsBudgetCuts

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
variable {js : List Job} {H D : Nat} {v : Job}

open Discount
variable {xs ys : List V} {es : List (V × V)} {bs : List (Discount.Block V)} {B : Rat}

variable {G₀ : DP.Graph V} {E : List (DP.Arc V)} {p₀ : DP.Entry V} {e : DP.Arc V}


/-- Numerical bounds for the arguments to each of the six kinds of
price table, both types of flow calls, both levels of dynamic
programming, and the final comparison of feasible walks. -/
structure Profile (H : Nat) (σ : Calibration.Choice) (I : Instance V) (B : Rat) : Prop where
  order : I.vertices.length ≤ H
  data : Raw H I
  budget : Size H B
  tables : AllTables H σ I
  flows : AllFlows H σ I
  internal : InnerDP H σ I
  outside : OuterDP H σ I
  scan : FinalScan H σ I

def profileBits (σ : Calibration.Choice) (N b : Nat) :=
  N + b + tableEnvelope σ N b + flowEnvelope σ N b +
    subEntryBits σ N b + generatedBits σ N b + finalBits N b

theorem profile_poly (σ : Calibration.Choice) : Bivariate (profileBits σ) := by
  intro n b u v
  have last := ((v.plus (Poly.constant 1)).times (u.plus (Poly.constant 1))).plus v
  exact (((((u.plus v).plus (table_envelope_poly σ u v)).plus (flow_envelope_poly σ u v)).plus
    (sub_entry_poly σ u v)).plus (generated_bits_poly σ u v)).plus last

theorem Raw.profile (h : Raw b I) (σ : Calibration.Choice) (budget : Size b B)
    (le : profileBits σ I.vertices.length b ≤ H) : Profile H σ I B := by
  unfold profileBits at le
  exact ⟨by omega,h.mono (by omega),budget.mono (by omega),h.all_tables σ (by omega),
    h.all_flows σ (by omega),h.inner_dp σ (by omega),h.outer_dp σ (by omega),
    h.final_scan σ (by omega)⟩

/-- In this bound there is no supplied width parameter. -/
theorem uniform_profile (σ : Calibration.Choice) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (B : Rat),
      Profile (C*(inputLength I B+1)^d) σ I B := by
  obtain ⟨C,d,u⟩ := Bivariate.uniform (f := profileBits σ) (profile_poly σ)
  refine ⟨C,d,?_⟩
  intro V dec I B
  obtain ⟨h,t⟩ := input_size I B
  exact h.profile σ t (u _ _)

end Orienteering.Bits
