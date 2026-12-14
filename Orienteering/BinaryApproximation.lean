import Orienteering.BinaryFullSolve

namespace Orienteering

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Discount.Carve.Band.Boundary.Whole
open Binary.Complete (run)
open Bits (inputLength)

variable {V : Type} [DecidableEq V]

/-- The binary evaluator generates its own candidate lists. The equality
concerns the ordered list of visited vertices, including repetitions. -/
theorem binary_route (I : Instance V) (s t : V) (B : Rat) :
    (run I s t B).out = Calibration.algorithm I s t B :=
  (Binary.Complete.run_spec I s t B).1.trans (approximate_eq I s t B)

/-- This bound also holds when the budget is smaller than the endpoint
distance. Feasibility is needed only for the approximation guarantee. -/
theorem binary_time :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (s t : V) (B : Rat),
      (run I s t B).work ≤ C*(inputLength I B+1)^d := by
  obtain ⟨C,d,h⟩ := Bits.Bivariate.uniform (f:=Binary.Complete.fullCost) Binary.Complete.full_poly
  exact ⟨C,d,fun V _ I s t B => Nat.le_trans
    (Binary.Complete.run_spec I s t B).2 (h _ _)⟩

/-- Fixed endpoints and the original budget. Work is the counter of
the binary evaluator, with the metric, rewards and budget supplied
as a binary table. The same returned walk satisfies both bounds. -/
theorem binary_two_approximation :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
      (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (s t : V) (B : Rat), I.d s t ≤ B →
      let z := run I s t B
      z.work ≤ C*(inputLength I B+1)^d ∧
      length I s t z.out ≤ B ∧ optimum I s t B ≤ 2*reward I s t z.out := by
  obtain ⟨C,d,h⟩ := binary_time
  refine ⟨C,d,?_⟩
  intro V dec I metric s t B hb
  refine ⟨h V I s t B,?_⟩
  dsimp only
  rw [binary_route]
  exact Calibration.performance I metric s t B hb

/-- Coverage in the construction used by the binary evaluator. -/
theorem binary_records (I : Instance V) :
    Program.Records I (Evaluation.generated (Evaluation.produce Calibration.choice I)) (Grid.size I) ∧
    ¬ PendingFor I (Evaluation.generated (Evaluation.produce Calibration.choice I)) ∧
    ∀ s t B, (run I s t B).out = (approximate I s t B).out :=
  ⟨computed_records I,computed_no_pending I,fun s t B => (Binary.Complete.run_spec I s t B).1⟩

end Orienteering
