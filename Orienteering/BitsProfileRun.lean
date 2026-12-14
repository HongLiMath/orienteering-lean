import Orienteering.BitsProfile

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


def runBits (σ : Calibration.Choice) (N b : Nat) := totalCost σ N + profileBits σ N b

theorem run_bits_poly (σ : Calibration.Choice) : Bivariate (runBits σ) :=
  fun u v => (composed (total_cost_poly σ) u).plus (profile_poly σ u v)

/-- The actual metered execution and the sizes of the main tables
have a common bound in terms of the original input. -/
theorem uniform_run :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a y : V) (B : Rat),
      let H := C*(inputLength I B+1)^d
      (approximate I a y B).work ≤ H ∧ Profile H Calibration.choice I B := by
  obtain ⟨C,d,u⟩ := Bivariate.uniform (f := runBits Calibration.choice)
    (run_bits_poly Calibration.choice)
  refine ⟨C,d,?_⟩
  intro V dec I a y B
  obtain ⟨h,t⟩ := input_size I B
  have q := u I.vertices.length (tally (numbers I B))
  exact ⟨Nat.le_trans (execute_all_le Calibration.choice I a y B)
     (Nat.le_trans (Nat.le_add_right ..) q),
    h.profile Calibration.choice t (Nat.le_trans (Nat.le_add_left ..) q)⟩

theorem profiled_approximation :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
      (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (a y : V) (B : Rat), I.d a y ≤ B →
      let z := approximate I a y B
      let H := C*(inputLength I B+1)^d
      z.work ≤ H ∧ Profile H Calibration.choice I B ∧
      Orienteering.length I a y z.out ≤ B ∧ optimum I a y B ≤ 2*reward I a y z.out := by
  obtain ⟨C,d,u⟩ := uniform_run
  exact ⟨C,d,fun V dec I metric a y B hb =>
    ⟨(u V I a y B).1,(u V I a y B).2,feasible_reward I metric a y B hb⟩⟩

end Orienteering.Bits
