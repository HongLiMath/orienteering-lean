import Orienteering

open Orienteering
open Orienteering.Binary.Complete (run)

example : ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
    (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (s t : V) (B : Rat), I.d s t ≤ B →
    let z := run I s t B
    z.work ≤ C * (Bits.inputLength I B + 1)^d ∧ length I s t z.out ≤ B ∧
    optimum I s t B ≤ 2 * reward I s t z.out :=
  binary_two_approximation

example : ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
    (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (s t : V) (B : Rat), I.d s t ≤ B →
    let z := run I s t B
    z.work ≤ C * (Bits.inputLength I B + 1)^d ∧ length I s t z.out ≤ B ∧
    ∀ p, length I s t p ≤ B → reward I s t p ≤ 2 * reward I s t z.out :=
  binary_every_walk

#print axioms Orienteering.binary_two_approximation
#print axioms Orienteering.binary_every_walk
#print axioms Orienteering.binary_records
#print axioms Orienteering.binary_coverage
#print axioms Orienteering.binary_route
#print axioms Orienteering.binary_time
#print axioms Orienteering.optimum_spec
#print Orienteering.Binary.Complete.solve
#print Orienteering.Binary.Complete.run
#print Orienteering.Bits.inputLength
#print Orienteering.reward
