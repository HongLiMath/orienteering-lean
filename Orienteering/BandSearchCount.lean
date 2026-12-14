import Orienteering.BandSearchGuess

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Poly

def partsBound (M N : Nat) :=
  N*N + N*(Carve.countBound M N * listBound (N*N) M)

def guessesBound (M U N : Nat) :=
  listBound N M * (listBound N U * listBound (partsBound M N) M)

omit [DecidableEq V] in
theorem parts_count (I : Instance V) (M : Nat) :
    (parts I M).length ≤ partsBound M I.vertices.length := by
  have ps := words_size (pairsOf I.vertices I.vertices) M
  rw [pairs_size] at ps
  simp only [parts,partsBound,List.length_append,List.length_map,pairs_size]
  apply Nat.add_le_add_left
  apply flat_size
  intro _ _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Carve.proposal_count I M))
  intro _ _
  rw [List.length_map]
  exact ps

omit [DecidableEq V] in
theorem guesses_count (I : Instance V) (M U : Nat) :
    (guesses I M U).length ≤ guessesBound M U I.vertices.length := by
  unfold guesses guessesBound
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (words_size I.vertices M))
  intro _ _
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (words_size I.vertices U))
  intro _ _
  rw [List.length_map]
  exact Nat.le_trans (words_size ..) (Carve.Band.listBound_mono (parts_count I M) M)

theorem parts_poly (M : Nat) : Poly (partsBound M) :=
  (input.times input).plus (input.times ((Carve.count_poly M).times
    (list_poly (input.times input) M)))

theorem guesses_poly (M U : Nat) : Poly (guessesBound M U) :=
  (list_poly input M).times ((list_poly input U).times (list_poly (parts_poly M) M))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
