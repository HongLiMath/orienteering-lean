import Orienteering.BinaryMakePoly

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {a₀ b₁ : V} {w : Nat} {inputs : List Fraction}


/-- Start with unrounded networks for every radius and pivot. Costs
here include generation of monotone graphs from the binary input,
the scale list, rounding, both arms of each pivot, and selection. -/
def reduceNetworks (T : Tables V) (k : Nat) (s t : V) (ps : List (NetPair V)) :=
  let N := T.vertices.length
  let u := joinPivots T k N s t ps
  let v := select T k s t u.out
  (⟨v.out,u.work+v.work+4*(N+1)⟩ : Eval _)

def fromNetworks (I : Instance V) (s t : V) (B : Rat) :=
  let k := inputLength I B
  reduceNetworks (tables I B k) k s t (rawPanels I s t (pivots I s t))

def networkWork (N b : Nat) :=
  N*pivotWork N (N+b)+1 + finalTime N b + 4*(N+1)

theorem network_work_poly : Bivariate networkWork := by
  intro n b u v
  exact (((u.times (pivot_work_poly u (u.plus v))).plus (Poly.constant 1)).plus
    (final_time_poly u v)).plus ((Poly.constant 4).times (u.plus (Poly.constant 1)))

theorem network_spec (I : Instance V) (s t : V) (B : Rat) :
    (fromNetworks I s t B).out = (approximate I s t B).out ∧
    (fromNetworks I s t B).work ≤ networkWork I.vertices.length (tally (numbers I B)) := by
  let N := I.vertices.length
  let k := inputLength I B
  let ps := pivots I s t
  let z := joinPivots (tables I B k) k N s t (rawPanels I s t ps)
  have orig := original_tables I B
  have p := orig.join_spec s t ps (fun _ h => h)
  have eq : z.out = finalists I s t := p.1
  have len : ps.length ≤ N := List.length_filter_le ..
  have v := Nat.le_trans p.2
    (Nat.add_le_add_right (Nat.mul_le_mul_right (pivotWork N k) len) 1)
  obtain ⟨f,l⟩ := orig.finalists s t
  have a : (approximate I s t B).work ≤ totalCost Calibration.choice N := execute_all_le ..
  have c := Nat.le_trans l (Nat.add_le_add_right
    (Nat.mul_le_mul_right (preferCost k+6) a) 1)
  change (select (tables I B k) k s t z.out).out = _ ∧ z.work +
    (select (tables I B k) k s t z.out).work + 4*(N+1) ≤ _
  rw [eq]
  exact ⟨f,Nat.add_le_add_right (Nat.add_le_add v c) _⟩

theorem binary_networks :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V),
      (∀ u v, u ≠ v → 0 < I.d u v) → ∀ (s t : V) (B : Rat), I.d s t ≤ B →
      let z := fromNetworks I s t B
      z.out = (approximate I s t B).out ∧ z.work ≤ C*(inputLength I B+1)^d ∧
      length I s t z.out ≤ B ∧ optimum I s t B ≤ 2*reward I s t z.out := by
  obtain ⟨C,d,h⟩ := Bivariate.uniform (f := networkWork) network_work_poly
  refine ⟨C,d,?_⟩
  intro V dec I metric s t B hb
  obtain ⟨e,w⟩ := network_spec I s t B
  refine ⟨e,Nat.le_trans w (h _ _),?_⟩
  dsimp only
  rw [e]
  exact feasible_reward I metric s t B hb


end Orienteering.Binary
