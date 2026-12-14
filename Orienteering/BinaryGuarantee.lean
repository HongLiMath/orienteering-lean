import Orienteering.BinaryFullRecords

namespace Orienteering

open Binary Bits
open Growth.Completion.Restricted.Series
open Loops.Regions.Search

variable {V : Type} [DecidableEq V]

/-- Even if the comparison walk is chosen after the solver has
returned, the very same output earns at least half its reward. -/
theorem binary_every_walk :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
      (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (s t : V) (B : Rat), I.d s t ≤ B →
      let z := Binary.Complete.run I s t B
      z.work ≤ C*(inputLength I B+1)^d ∧
      length I s t z.out ≤ B ∧
      ∀ o, length I s t o ≤ B → reward I s t o ≤ 2*reward I s t z.out := by
  obtain ⟨C,d,h⟩ := binary_two_approximation
  refine ⟨C,d,?_⟩
  intro V dec I metric s t B hb
  obtain ⟨w,l,p⟩ := h V I metric s t B hb
  exact ⟨w,l,fun o ho => Rat.le_trans ((optimum_spec I s t B hb).2 o ho) p⟩

/-- All choices of radii are generated before the comparison. -/
theorem binary_coverage (I : Instance V) (B : Rat) (s t : V) (ne : s ≠ t) :
    let k := inputLength I B
    let z := Binary.Complete.build (tables I B k) k s t ⟨I,B,original_tables I B⟩
    z.work ≤ Binary.Complete.buildCost I.vertices.length k ∧
    ∀ o, (route s t o).Nodup → ¬ Grid.Forward I s s t o →
      ∀ R, Grid.Maximum I s (Grid.pairs (route s t o)) R →
      ∃ a ∈ z.out, NetworkCopy (registerWidth I.vertices.length k) a
        (Calibration.builder Calibration.choice I s t R) ∧
        Landmarks.AtPath I (Calibration.builder Calibration.choice I) s t o R :=
  Binary.Complete.build_covers (original_tables I B) _ ne

end Orienteering
