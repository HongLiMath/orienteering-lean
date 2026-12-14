import Orienteering.BandSearchPartCost

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary.Generate Meter Poly
variable {X Y Z T : Type} {i j k : Nat}

theorem wordCost_mono (le : i ≤ j) (k : Nat) : wordCost i k ≤ wordCost j k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [wordCost,wordCost]
    exact Nat.add_le_add (Nat.add_le_add ih (Nat.add_le_add (Nat.mul_le_mul le
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Carve.Band.listBound_mono le k)) (Nat.le_refl _)))
      (Nat.le_refl _))) (Nat.le_refl _)

def generate (I : Instance V) (M U : Nat) : Meter.Result (List (Guess V)) :=
  let a := generateParts I M
  let b := enumerate I.vertices M
  let c := enumerate I.vertices U
  let p := enumerate a.out M
  let q := triples Guess.mk b.out c.out p.out
  ⟨q.out,a.work+b.work+c.work+p.work+q.work+9⟩

def cost (M U N : Nat) :=
  partsCost M N + wordCost N M + wordCost N U + wordCost (partsBound M N) M +
    tripleCost (listBound N M) (listBound N U) (listBound (partsBound M N) M) + 9

omit [DecidableEq V] in
theorem generate_eq (I : Instance V) (M U : Nat) :
    (generate I M U).out = guesses I M U ∧
    (generate I M U).work ≤ cost M U I.vertices.length := by
  have a := generateParts_eq I M
  have b := enumerate_eq I.vertices M
  have c := enumerate_eq I.vertices U
  have d := enumerate_eq (parts I M) M
  have le := parts_count I M
  simp only [generate,a.1,b.1,c.1,d.1]
  refine ⟨(triples_eq ..).1,?_⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add a.2 b.2) c.2) (Nat.le_trans d.2 (wordCost_mono le M)))
      (triple_le Guess.mk (words_size ..) (words_size ..)
        (Nat.le_trans (words_size ..) (Carve.Band.listBound_mono le M)))) (Nat.le_refl _)

theorem cost_poly (M U : Nat) : Poly (cost M U) :=
  (((((partsCost_poly M).plus (word_poly input M)).plus (word_poly input U)).plus
    (word_poly (parts_poly M) M)).plus (triple_poly (list_poly input M)
      (list_poly input U) (list_poly (parts_poly M) M))).plus (constant 9)

theorem generate_bound (M U : Nat) :
    ∃ c d : Nat, ∀ (V : Type) (I : Instance V),
      (generate I M U).out = guesses I M U ∧
      (generate I M U).work ≤ c*(I.vertices.length+1)^d := by
  obtain ⟨c,d,h⟩ := cost_poly M U
  exact ⟨c,d,fun _ I => ⟨(generate_eq I M U).1,Nat.le_trans (generate_eq I M U).2 (h _)⟩⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
