import Orienteering.BinaryBatchPoly

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {I : Instance V} {a y₀ : V} [DecidableEq V] {b : Nat} {σ : Calibration.Choice}


/-- Starting at the two lists of graphs prepared for each pivot.
This stage includes reading arc rewards, solving all the rounded
tables, making the walks simple, and the final budget check. -/
def finish (T : Tables V) (k : Nat) (s t : V) (ps : List (Pair V)) :=
  let N := T.vertices.length
  let u := gatherPivots (outerWidth Calibration.choice N k) N s t ps
  let v := select T k s t u.out
  (⟨v.out,u.work+v.work+4*(N+1)⟩ : Eval _)

def fromGraphs (I : Instance V) (s t : V) (B : Rat) :=
  let k := inputLength I B
  finish (tables I B k) k s t (panels I s t (pivots I s t))

def finishCost (N b : Nat) :=
  N*pivotCost N (N+b)+1 + finalTime N b + 4*(N+1)

theorem finish_poly : Bivariate finishCost := by
  intro n b u v
  exact (((u.times (pivot_cost_poly u (u.plus v))).plus (Poly.constant 1)).plus
    (final_time_poly u v)).plus ((Poly.constant 4).times (u.plus (Poly.constant 1)))

theorem finish_spec (I : Instance V) (s t : V) (B : Rat) :
    (fromGraphs I s t B).out = (approximate I s t B).out ∧
    (fromGraphs I s t B).work ≤ finishCost I.vertices.length (tally (numbers I B)) := by
  let N := I.vertices.length
  let k := inputLength I B
  let ps := pivots I s t
  let z := gatherPivots (outerWidth Calibration.choice N k) N s t (panels I s t ps)
  have orig := original_tables I B
  have p := pivot_spec orig.raw s t ps (fun _ h => h)
  have eq : z.out = finalists I s t := p.1
  have len : ps.length ≤ N := List.length_filter_le ..
  have v := Nat.le_trans p.2
    (Nat.add_le_add_right (Nat.mul_le_mul_right (pivotCost N k) len) 1)
  obtain ⟨f,l⟩ := orig.finalists s t
  have a : (approximate I s t B).work ≤ totalCost Calibration.choice N := execute_all_le ..
  have c := Nat.le_trans l (Nat.add_le_add_right
    (Nat.mul_le_mul_right (preferCost k+6) a) 1)
  change (select (tables I B k) k s t z.out).out = _ ∧ z.work +
    (select (tables I B k) k s t z.out).work + 4*(N+1) ≤ _
  rw [eq]
  exact ⟨f,Nat.add_le_add_right (Nat.add_le_add v c) _⟩

theorem binary_finish :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
      (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (s t : V) (B : Rat), I.d s t ≤ B →
      let z := fromGraphs I s t B
      z.out = (approximate I s t B).out ∧ z.work ≤ C*(inputLength I B+1)^d ∧
      length I s t z.out ≤ B ∧ optimum I s t B ≤ 2*reward I s t z.out := by
  obtain ⟨C,d,h⟩ := Bivariate.uniform (f := finishCost) finish_poly
  refine ⟨C,d,?_⟩
  intro V dec I metric s t B hb
  obtain ⟨e,w⟩ := finish_spec I s t B
  refine ⟨e,Nat.le_trans w (h _ _),?_⟩
  dsimp only
  rw [e]
  exact feasible_reward I metric s t B hb

end Orienteering.Binary
