import Orienteering.BandAxisSlicePrepend

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Blocks
open Carve
variable {E p T L W q h k k' : Nat} {s : Carve.Scales p T E}
  {c : Parameters} {R B₀ : Rat} {xs ys : List V} {F : Nat}

open Carve.Band Carve.Band.Boundary
variable {l r b σ γ δ : Rat} {u w : V} {e : V × V} {fs gs hs ds ts : Pairs V}

variable {S : Slice I a R l r x u v w y fs hs ts gs}
  {mid : List (Part V)} {ps : List (Part V)}

variable {plan₀ : Carve.Plan V} {A T₀ : V} {m₀ : Nat}


theorem starts_gap (x y z u : V) (fs : Pairs V) (ps : List (Part V))
    (m : z ∈ markers x y (putGap x u fs ps)) :
    (z = u ∧ fs ≠ []) ∨ z ∈ markers x y ps := by
  cases fs with
  | nil => exact .inr m
  | cons e fs =>
    change z ∈ Search.ends x y (x,u) ++ markers x y ps at m
    rcases List.mem_append.mp m with h|h
    · left
      simp only [Search.ends,if_true,List.nil_append] at h
      split at h <;> simp_all
    exact .inr h

theorem rest_gap (x : V) (ps₀ : Sequence c I a g w y gs ps ds n)
    (m : z ∈ markers x y (putGap v w ts ps)) :
    (z = v ∧ ts++gs ≠ []) ∨ (z = w ∧ gs ≠ []) ∨ z ∈ markers w y ps := by
  have rest (k : z ∈ markers x y ps) : (z = w ∧ gs ≠ []) ∨ z ∈ markers w y ps := by
    obtain ⟨e,me,h⟩ := List.mem_flatMap.mp k
    by_cases eq : z = w
    · exact .inl ⟨eq,ps₀.has_gap me⟩
    right
    refine List.mem_flatMap.mpr ⟨_,me,?_⟩
    rcases List.mem_append.mp h with l|r
    · apply List.mem_append.mpr
      left
      split at l
      · exact (List.not_mem_nil l).elim
      have e₀ : z = e.1 := List.mem_singleton.mp l
      rw [if_neg (show e.1 ≠ w by grind)]
      exact l
    exact List.mem_append.mpr (.inr r)
  cases ts with
  | nil => exact .inr (rest m)
  | cons e ts =>
    change z ∈ Search.ends x y (v,w) ++ markers x y ps at m
    rcases List.mem_append.mp m with h|h
    · rcases List.mem_append.mp h with l|r
      · left
        split at l <;> simp_all
      right; left
      split at r
      · exact (List.not_mem_nil r).elim
      refine ⟨List.mem_singleton.mp r,?_⟩
      intro nil
      have t := ps₀.path.1
      rw [nil] at t
      cases t
      contradiction
    exact .inr (rest h)

theorem classify (tail : Sequence c I a g w y gs ps ds n)
    (m : z ∈ markers x y (prepend x u v w fs ts plan₀ qs ps)) :
    (z = u ∧ fs ≠ []) ∨ (z = v ∧ ts++gs ≠ []) ∨
      (z = w ∧ gs ≠ []) ∨ z ∈ markers w y ps :=
  (starts_gap _ _ _ _ _ _ m).imp_right (fun k => rest_gap x tail k)

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
