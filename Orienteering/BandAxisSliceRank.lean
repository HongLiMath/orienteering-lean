import Orienteering.BandAxisSliceSuffix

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


theorem tail_nonempty (tail : Sequence c I a g w y gs ps ds n)
    (m : z ∈ markers w y ps) : gs ≠ [] := by
  obtain ⟨e,h,_⟩ := List.mem_flatMap.mp m
  exact tail.has_gap h

theorem Slice.classify (S : Slice I a R l r x u v w y fs hs ts gs) (tail : Sequence c I a g w y gs ps ds n)
    (m : z ∈ markers x y (Blocks.prepend x u v w fs ts plan₀ qs ps)) :
    (z = u ∧ I.d a x < l ∧ I.d a u ≤ l+6*R) ∨
    (z = v ∧ r ≤ I.d a v) ∨ (z ∈ w::markers w y ps ∧ r+11*R ≤ I.d a z) := by
  rcases Blocks.classify tail m with ⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩|h
  · exact .inl ⟨rfl,S.start.bound ne⟩
  · exact .inr (.inl ⟨rfl,S.stop.stop.resolve_right ne⟩)
  · exact .inr (.inr ⟨.head _,S.high ne (.head _)⟩)
  exact .inr (.inr ⟨.tail _ h,S.high (tail_nonempty tail h) (tail.inside h)⟩)

theorem Slice.ranked (S : Slice I a R l r x u v w y fs hs ts gs) (tail : Sequence c I a g w y gs ps ds n)
    (rank : Ranked I a w y ps gs)
    (sep : l+10*R ≤ r) (beginning : I.d a x ≤ r)
    (plan₀ : Carve.Plan V) (qs : Pairs V) :
    Ranked I a x y (Blocks.prepend x u v w fs ts plan₀ qs ps) (fs++(hs++(ts++gs))) := by
  have p := S.pos
  have u₀ := S.beginAt
  have v₀ := S.finishAt
  constructor
  · intro z m
    rcases S.classify tail m with h|h|h <;> grind
  intro z mz z' mz' pre
  have back := (ordered_pair (Rat.le_of_lt p) S.lim pre).1
  rcases S.classify tail mz with left|middle|right <;>
    rcases S.classify tail mz' with first|second|last
  all_goals try exact S.tail_sorted tail rank _ right.1 _ last.1 pre
  all_goals grind

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
