import Orienteering.BandAxisLeft

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n}

variable {z₀ : Node V n}

omit [DecidableEq V] in
theorem trim_suffix (pos : 0 ≤ R)
    (fine : steps_le I R (x::(xs ++ post)))
    (far : ∀ u ∈ post, ¬ (subdivide I n).d z₀ (.inl u) ≤ W+R) :
    refined n (x::xs) ⊆ refined n (x::(xs ++ post)) ∧
    ∀ r ∈ refined n (x::(xs ++ post)), (subdivide I n).d z₀ r ≤ W →
      r ∈ refined n (x::xs) := by
  induction xs generalizing x with
  | nil =>
    constructor
    · intro v m
      obtain rfl := List.mem_singleton.mp m
      exact .head _
    intro r m close
    cases post with
    | nil => exact m
    | cons y ys =>
      rw [List.nil_append,refined_pair] at m
      rcases List.mem_cons.mp m with rfl | rest
      · exact .head _
      rcases List.mem_append.mp rest with edge | tail
      · exact (far y (.head _) (near_edge edge fine.1 close).2).elim
      have h := trim_prefix (xs := []) pos (by rw [List.append_nil]; exact tail_le fine) far
      rw [List.append_nil] at h
      exact (List.not_mem_nil (h.2.2 r tail close)).elim
  | cons y ys ih =>
    obtain ⟨sub,take⟩ := ih (x := y) (tail_le fine)
    rw [List.cons_append,refined_pair,refined_pair]
    constructor
    · intro r m
      rcases List.mem_cons.mp m with rfl|m
      · exact .head _
      exact .tail _ (List.mem_append.mpr ((List.mem_append.mp m).imp id (fun k => sub k)))
    intro r m near
    rcases List.mem_cons.mp m with rfl|m
    · exact .head _
    exact .tail _ (List.mem_append.mpr ((List.mem_append.mp m).imp id (fun k => take r k near)))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
