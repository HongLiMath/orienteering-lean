import Orienteering.BinaryGeometryPoly

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {i₀ : Fin m} {v₁ v₂ : Node V m}
    {xs ys : List V}
open Prune.Trim (gap)


def resolve (T : Tables V) (k : Nat) (s t : V) (ps : List (BatchPair V)) :=
  let z := subdivideData T k (Calibration.stepsize Calibration.choice)
  let w := reduceBatches T z.out k s t ps
  (⟨w.out,z.work+w.work+6⟩ : Eval _)

def fromLists (I : Instance V) (s t : V) (B : Rat) :=
  let k := inputLength I B
  resolve (tables I B k) k s t (allBatches I s t (pivots I s t))

def listWork (N b : Nat) :=
  subdivisionCost (Calibration.stepsize Calibration.choice) N (N+b) + fromBatchCost N b + 6

theorem list_work_poly : Bivariate listWork := by
  intro N b a c
  exact ((subdivision_cost_poly _ a (a.plus c)).plus (from_batch_poly a c)).plus (Poly.constant 6)

theorem list_spec (I : Instance V) (s t : V) (B : Rat) :
    (fromLists I s t B).out = (approximate I s t B).out ∧
    (fromLists I s t B).work ≤ listWork I.vertices.length (tally (numbers I B)) := by
  obtain ⟨d,c⟩ := (original_tables I B).subdivide_data (Calibration.stepsize Calibration.choice)
  obtain ⟨e,v⟩ := SubData.reduce_spec (B := B) d s t
  exact ⟨e,Nat.add_le_add_right (Nat.add_le_add c v) _⟩

theorem binary_lists :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
      (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (s t : V) (B : Rat), I.d s t ≤ B →
      let z := fromLists I s t B
      z.out = (approximate I s t B).out ∧ z.work ≤ C*(inputLength I B+1)^d ∧
      length I s t z.out ≤ B ∧ optimum I s t B ≤ 2*reward I s t z.out := by
  obtain ⟨C,d,h⟩ := Bivariate.uniform (f := listWork) list_work_poly
  refine ⟨C,d,?_⟩
  intro V dec I metric s t B hb
  obtain ⟨e,w⟩ := list_spec I s t B
  refine ⟨e,Nat.le_trans w (h _ _),?_⟩
  dsimp only
  rw [e]
  exact feasible_reward I metric s t B hb



end Orienteering.Binary
