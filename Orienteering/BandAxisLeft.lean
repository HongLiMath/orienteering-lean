import Orienteering.BandAxisEdge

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

def steps_le (I : Instance V) (R : Rat) : List V → Prop
  | [] => True
  | x :: xs => Cuts.Fine I R x xs

omit [DecidableEq V] in
theorem tail_le (h : steps_le I R (x::xs)) : steps_le I R xs := by
  cases xs with
  | nil => trivial
  | cons => exact h.2

omit [DecidableEq V] in
theorem trim_prefix (pos : 0 ≤ R)
    (fine : steps_le I R (pre ++ xs))
    (far : ∀ u ∈ pre, ¬ (subdivide I n).d z₀ (.inl u) ≤ W+R) :
    steps_le I R xs ∧ refined n xs ⊆ refined n (pre ++ xs) ∧
    ∀ r ∈ refined n (pre ++ xs), (subdivide I n).d z₀ r ≤ W → r ∈ refined n xs := by
  induction pre with
  | nil => exact ⟨fine,fun _ m => m,fun _ m _ => m⟩
  | cons x pre ih =>
    rw [List.cons_append] at fine ⊢
    obtain ⟨fx,rest⟩ := List.forall_mem_cons.mp far
    obtain ⟨st,sub,keep⟩ := ih (tail_le fine) rest
    refine ⟨st,?_,?_⟩
    · intro v m
      have u := sub m
      cases e : pre ++ xs with
      | nil => rw [e] at u; contradiction
      | cons y ys =>
        rw [e] at u
        rw [refined_pair]
        exact .tail _ (List.mem_append.mpr (.inr u))
    intro v m close
    rcases e : pre ++ xs with _|⟨y,ys⟩
    · rw [e] at m
      have eq : v = .inl x := List.mem_singleton.mp m
      rw [eq] at close
      exact (fx (by grind)).elim
    rw [e,refined_pair] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact (fx (by grind)).elim
    rcases List.mem_append.mp m with edge|tail
    · rw [e] at fine
      exact (fx (near_edge edge fine.1 close).1).elim
    exact keep v (e.symm ▸ tail) close

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
