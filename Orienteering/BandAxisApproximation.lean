import Orienteering.BandAxisEntireRun
import Orienteering.BandAxisPending

namespace Orienteering

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Discount.Carve.Band.Boundary.Whole
variable {V : Type} [DecidableEq V]

/-- The input consists of the metric instance, two endpoints and the
original budget. The output list specifies the intermediate vertices. -/
def approximate (I : Instance V) (a b : V) (B : Rat) : Growth.Meter.Result (List V) :=
  Evaluation.executeAll Calibration.choice I a b B

theorem computed_records (I : Instance V) :
    Program.Records I (Evaluation.generated (Evaluation.produce Calibration.choice I)) (Grid.size I) := by
  rw [Evaluation.produce_eq]
  exact Calibration.records _ _

theorem computed_no_pending (I : Instance V) :
    ¬ PendingFor I (Evaluation.generated (Evaluation.produce Calibration.choice I)) := by
  rw [Evaluation.produce_eq]
  exact no_pending_for I

theorem approximate_eq (I : Instance V) (a b : V) (B : Rat) :
    (approximate I a b B).out = Calibration.algorithm I a b B :=
  Evaluation.execute_all_eq I a b B

theorem feasible_reward (I : Instance V) (metric : ∀ u v, u ≠ v → 0 < I.d u v)
    (a b : V) (B : Rat) (hb : I.d a b ≤ B) :
    let w := (approximate I a b B).out
    length I a b w ≤ B ∧ optimum I a b B ≤ 2 * reward I a b w := by
  rw [approximate_eq]
  exact Calibration.performance I metric a b B hb

/-- The polynomial is uniform in the metric, rewards, endpoints and
budget. Work is measured in the arithmetic model of Growth.Meter. -/
theorem arithmetic_time :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      (approximate I a b B).work ≤ C*(I.vertices.length+1)^d :=
  Evaluation.uniform_execution Calibration.choice

/-- A single execution supplies the work bound and both guarantees
on the very same returned walk. -/
theorem two_approximation :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
      (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (a b : V) (B : Rat), I.d a b ≤ B →
      let z := approximate I a b B
      z.work ≤ C*(I.vertices.length+1)^d ∧
      length I a b z.out ≤ B ∧ optimum I a b B ≤ 2 * reward I a b z.out := by
  obtain ⟨C,d,h⟩ := arithmetic_time
  exact ⟨C,d,fun V _ I metric a b B hb =>
    ⟨h V I a b B,feasible_reward I metric a b B hb⟩⟩

end Orienteering
