import Orienteering.CarveMesh

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


open Growth.Completion.Restricted.Series.Loops Refine Poly

def countBound (M N : Nat) :=
  listBound N M * (listBound (N*N) M * listBound (N*N) M)

theorem count_poly (M : Nat) : Poly (countBound M) := by
  have ps := list_poly (input.times input) M
  exact (list_poly input M).times (ps.times ps)

theorem proposal_count (I : Instance V) (M : Nat) :
    (proposals I M).length ≤ countBound M I.vertices.length := by
  let ps := words (pairsOf I.vertices I.vertices) M
  have bound : ps.length ≤ listBound (I.vertices.length*I.vertices.length) M := by
    have h := words_size (pairsOf I.vertices I.vertices) M
    rwa [pairs_size] at h
  unfold proposals countBound
  apply Nat.le_trans _ (Nat.mul_le_mul (words_size I.vertices M) (Nat.mul_le_mul bound bound))
  apply flat_size
  intro _ _
  apply flat_size
  intro _ _
  rw [List.length_map]
  exact Nat.le_refl _

theorem proposal_size {M : Nat} {w : Plan V} (m : w ∈ proposals I M) :
    w.starts.length ≤ M ∧ w.keep.length ≤ M ∧ w.links.length ≤ M := by
  obtain ⟨vs,mv,ml⟩ := List.mem_flatMap.mp m
  obtain ⟨ks,mk,ms⟩ := List.mem_flatMap.mp ml
  obtain ⟨ls,member,rfl⟩ := List.mem_map.mp ms
  exact ⟨Landmark.word_length mv,Landmark.word_length mk,Landmark.word_length member⟩

def nodes (n N : Nat) := N + N*(N*n)

theorem node_poly (n : Nat) : Poly (nodes n) :=
  input.plus (input.times (input.times (constant n)))

theorem subdivided_count (I : Instance V) (n M : Nat) :
    (proposals (subdivide I n) M).length ≤ countBound M (nodes n I.vertices.length) := by
  have eq : (subdivide I n).vertices.length = nodes n I.vertices.length := all_length I n
  rw [← eq]
  exact proposal_count _ _

theorem uniform_count (n M : Nat) :
    ∃ C k : Nat, ∀ (V : Type) (I : Instance V),
      (proposals (subdivide I n) M).length ≤ C*(I.vertices.length+1)^k := by
  obtain ⟨C,k,h⟩ := composed (count_poly M) (node_poly n)
  exact ⟨C,k,fun _ I => Nat.le_trans (subdivided_count I n M) (h _)⟩

end Orienteering.Discount.Carve
