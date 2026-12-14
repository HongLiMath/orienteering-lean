import Orienteering.BinaryBatchWork

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}

open Growth.Completion.Restricted.Series
variable {cfg : Landmarks.Config}

open Program.Parallel (arc)
variable {other : Program.Network V} {Y : Net V} {t₀ : Nat}
    {D₁ D₂ : Eval (Net V)}

variable {S : Tables (Node V (stepsize σ))}

variable {J₀ : Tables (Node V (stepsize Calibration.choice))}
    {inputs : List Fraction} {prices : List Rat}
    {nets : List (Program.Network V)} {copies₀ : List (Net V)}
variable {S₀ : Refined V}

def reduceBatches (T : Tables V) (S : Refined V) (k : Nat) (s t : V) (ps : List (BatchPair V)) :=
  let N := T.vertices.length
  let u := solvePivots T S k N s t ps
  let v := select T k s t u.out
  (⟨v.out,u.work+v.work+4*(N+1)⟩ : Eval _)

def subInput (I : Instance V) (k : Nat) : Refined V :=
  let l := stepsize Calibration.choice
  tables (subdivide I l) 0 (subWidth l I.vertices.length k)

theorem sub_input (h : Raw k I) : SubData k (subInput I k) I := by
  let l := stepsize Calibration.choice
  have e : (subdivide I l).vertices.length = orderSub l I.vertices.length := all_length ..
  have p := refined_tables h l
  dsimp only at p
  rw [e] at p
  exact p

def fromBatches (I : Instance V) (s t : V) (B : Rat) :=
  let k := inputLength I B
  reduceBatches (tables I B k) (subInput I k) k s t (allBatches I s t (pivots I s t))

def fromBatchCost (N b : Nat) :=
  N*pivotBatchCost N (N+b)+1 + finalTime N b + 4*(N+1)

theorem from_batch_poly : Bivariate fromBatchCost := by
  intro n b u v
  exact (((u.times (pivot_batch_poly u (u.plus v))).plus (Poly.constant 1)).plus
    (final_time_poly u v)).plus ((Poly.constant 4).times (u.plus (Poly.constant 1)))

theorem SubData.reduce_spec (a : SubData (inputLength I B) S₀ I) (s t : V) :
    let k := inputLength I B
    let z := reduceBatches (tables I B k) S₀ k s t (allBatches I s t (pivots I s t))
    z.out = (approximate I s t B).out ∧ z.work ≤ fromBatchCost I.vertices.length (tally (numbers I B)) := by
  let N := I.vertices.length
  let k := inputLength I B
  let ps := pivots I s t
  let z := solvePivots (tables I B k) S₀ k N s t (allBatches I s t ps)
  have orig := original_tables I B
  have p := orig.solve_pivots a s t ps (fun _ h => h)
  have eq : z.out = finalists I s t := p.1
  have len : ps.length ≤ N := List.length_filter_le ..
  have v := Nat.le_trans p.2
    (Nat.add_le_add_right (Nat.mul_le_mul_right (pivotBatchCost N k) len) 1)
  obtain ⟨f,l⟩ := orig.finalists s t
  have a : (approximate I s t B).work ≤ totalCost Calibration.choice N := execute_all_le ..
  have c := Nat.le_trans l (Nat.add_le_add_right
    (Nat.mul_le_mul_right (preferCost k+6) a) 1)
  change (select (tables I B k) k s t z.out).out = _ ∧ z.work +
    (select (tables I B k) k s t z.out).work + 4*(N+1) ≤ _
  rw [eq]
  exact ⟨f,Nat.add_le_add_right (Nat.add_le_add v c) _⟩

theorem binary_batches :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
      (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (s t : V) (B : Rat), I.d s t ≤ B →
      let z := fromBatches I s t B
      z.out = (approximate I s t B).out ∧ z.work ≤ C*(inputLength I B+1)^d ∧
      length I s t z.out ≤ B ∧ optimum I s t B ≤ 2*reward I s t z.out := by
  obtain ⟨C,d,h⟩ := Bivariate.uniform (f := fromBatchCost) from_batch_poly
  refine ⟨C,d,?_⟩
  intro V dec I metric s t B hb
  obtain ⟨e,w⟩ := SubData.reduce_spec (B := B) (sub_input (original_tables I B).raw) s t
  refine ⟨e,Nat.le_trans w (h _ _),?_⟩
  dsimp only [fromBatches]
  rw [e]
  exact feasible_reward I metric s t B hb



end Orienteering.Binary
