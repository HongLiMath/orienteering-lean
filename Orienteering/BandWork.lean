import Orienteering.BandGain

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Refine Poly Growth.Param

/-- A unit for a list constructor or dispatch. In a nonzero level of
words the smaller table is shared. For each letter, allow a traversal
of the table, one cons per word, and a copy of the outer spine. -/
def wordWork {U : Type} (alphabet : List U) : Nat → Nat
  | 0 => 2
  | j+1 =>
    wordWork alphabet j + 3 +
      Param.visits (fun _ => 4 + 6*(words alphabet j).length) alphabet

def generation (I : Instance V) (k : Nat) :=
  let N := I.vertices.length
  let alphabet := pairsOf I.vertices I.vertices
  (3 + N*(5+6*N)) + wordWork alphabet k +
    Param.visits (fun rs => 5 + 6*rs.length) (choices I k) + 1

def wordBudget (N : Nat) : Nat → Nat
  | 0 => 2
  | j+1 => wordBudget N j + 3 + N*(4+6*listBound N j)

theorem word_le {U : Type} (alphabet : List U) (k : Nat) :
    wordWork alphabet k ≤ wordBudget alphabet.length k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [wordWork,wordBudget]
    exact Nat.add_le_add (Nat.add_le_add_right ih 3) (Param.visits_bound fun _ _ =>
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (words_size alphabet j)) 4)

theorem word_poly {f : Nat → Nat} (p : Poly f) (k : Nat) :
    Poly (fun n => wordBudget (f n) k) := by
  induction k with
  | zero => exact constant 2
  | succ j ih =>
    exact (ih.plus (constant 3)).plus
      (p.times ((constant 4).plus ((constant 6).times (Refine.list_poly p j))))

def generationBound (k N : Nat) :=
  (3 + N*(5+6*N)) + wordBudget (N*N) k +
    listBound (N*N) k * (5+6*k) + 1

theorem generation_poly (k : Nat) : Poly (generationBound k) :=
  let a := input.times input
  let b := (constant 3).plus (input.times ((constant 5).plus ((constant 6).times input)))
  ((b.plus (word_poly a k)).plus ((Refine.list_poly a k).times (constant (5+6*k)))).plus
    (constant 1)

theorem generation_le (I : Instance V) (k : Nat) :
    generation I k ≤ generationBound k I.vertices.length := by
  have wordsLe := word_le (pairsOf I.vertices I.vertices) k
  have rows : (choices I k).length ≤ listBound (I.vertices.length*I.vertices.length) k := by
    rw [choices,← pairs_size]
    exact words_size ..
  rw [pairs_size] at wordsLe
  apply Nat.add_le_add_right
  apply Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) wordsLe)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ rows)
  intro rs m
  have le : rs.length ≤ k := Landmark.word_length m
  omega

theorem uniform_generation (k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) (I : Instance V),
      generation I k ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := generation_poly k
  exact ⟨C,d,fun _ I => Nat.le_trans (generation_le I k) (h _)⟩

end Orienteering.Discount.Carve.Band
