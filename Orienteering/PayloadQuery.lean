import Orienteering.PayloadPlain

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

open Loops
variable {ps : List (Port V)} {ex : List (Proposal V)} {a t : V} {γ limit : Rat}
  {q : Query V} {g : Proposal V} {js : List Job}

def volume (g : Proposal V) : Nat :=
  match g.action with
  | .link => 0
  | .walk _ tail => tail.length

theorem volume_le (I : Instance V) (a : V) (L : DP.Labels V) (g : Proposal V) :
    (emitAt I a L g).emit.length ≤ volume g + 2 := by
  obtain ⟨i,j,act⟩ := g
  cases act
  · exact Nat.le_succ _
  simp only [volume,emitAt,route,List.length_cons,List.length_nil,List.length_append]
  omega

theorem field_le {lo hi : List V} {r u w : Nat} {δ fee : Rat}
    (mem : g ∈ (fieldQuery I a x y γ limit lo hi η r u w).emit js δ fee m) :
    volume g ≤ plainSize I.vertices.length := by
  let J := field I a x y γ limit lo hi
  change g ∈ (whole J (terminals x y) (plainPlan x y) (bareScheme η) fee δ m 1 r js
    (plainLayout x y)).map (submit u w y (back x (ball I x limit))) at mem
  obtain ⟨e,m,eq⟩ := List.mem_map.mp mem
  rw [← eq]
  have le := plain_whole m
  change (e.emit.filterMap (back x (ball I x limit))).tail.length ≤ _
  rw [List.length_tail]
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (List.length_filterMap_le ..) le)

theorem queries {δ fee : Rat} (has : q ∈ fieldQueries I a t ps γ limit η)
    (mem : g ∈ q.emit js δ fee m) : volume g ≤ plainSize I.vertices.length := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp has
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  exact field_le mem

theorem fixed (h : ∀ p ∈ ex, volume p ≤ n)
    (mem : g ∈ passesFor I ps ++ singles I a t (borders I a t ++ ps) ++ ex) :
    volume g ≤ n := by
  rcases List.mem_append.mp mem with first|m
  · rcases List.mem_append.mp first with m|m
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact Nat.zero_le _
    obtain ⟨_,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact Nat.zero_le _
  exact h g m

end Orienteering.Growth.Completion.Payload
