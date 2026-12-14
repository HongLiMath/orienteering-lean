import Orienteering.BitsTableEnvelope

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


/-- All price tables for one instance, including before the port
sets are known. The pairs of vertices used for those scans need not
be the endpoints of the final walk. -/
def AllTables (H : Nat) (σ : Calibration.Choice) (I : Instance V) :=
  ∀ a y R, R ∈ Grid.radii I → ∀ hR : 0 < R,
    let cfg := Landmarks.settingFor breadth (level σ) R
    LandTables H cfg I a R ∧ FieldTables H cfg I a y R ∧
    ∀ u : Mode, LaneTables H σ I a y hR u

theorem Raw.all_tables (h : Raw b I) (σ : Calibration.Choice)
    (le : tableEnvelope σ I.vertices.length b ≤ H) : AllTables H σ I := by
  intro a y R mem pos cfg
  have width : Size ((breadth+1)+radiusBits b) cfg.width :=
    (Size.index (Nat.le_refl (breadth+1))).mul (h.radius mem)
  let N := I.vertices.length
  change landTableBits cfg N b ((breadth+1)+radiusBits b) +
    fieldTableBits cfg N b (radiusBits b) + laneTableBits σ N b ≤ H at le
  exact ⟨h.land_tables a width (Nat.le_trans (Nat.le_trans (Nat.le_add_right ..)
      (Nat.le_add_right ..)) le),
    h.field_tables cfg a y (h.radius mem) (Nat.le_trans (Nat.le_trans (Nat.le_add_left ..)
      (Nat.le_add_right ..)) le),
    fun u => h.lane_tables σ a y mem pos u (Nat.le_trans (Nat.le_add_left ..) le)⟩

theorem uniform_tables (σ : Calibration.Choice) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (b : Nat), Raw b I →
      AllTables (C*(I.vertices.length+b+1)^d) σ I := by
  obtain ⟨C,d,u⟩ := Bivariate.uniform (f := tableEnvelope σ) (table_envelope_poly σ)
  exact ⟨C,d,fun _ _ _ _ h => h.all_tables σ (u _ _)⟩

end Orienteering.Bits
