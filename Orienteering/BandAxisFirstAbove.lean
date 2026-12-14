import Orienteering.BandAxisJointPlan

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


/-- Stop at the first vertex whose projection reaches the level.
If the strip ends first, no further interval has to be processed. -/
structure Crossing (I : Instance V) (a : V) (R l : Rat) (x u y : V)
    (fs gs : Pairs V) : Prop where
  left : Trail x u fs
  right : Trail u y gs
  before : ∀ z ∈ chain x fs, z ≠ u → I.d a z < l
  bound : fs ≠ [] → I.d a x < l ∧ I.d a u ≤ l+6*R
  stop : l ≤ I.d a u ∨ gs = []

omit [DecidableEq V] in
theorem seek (tr : Trail x y es) (sm : Strip.Small I a R (chain x es)) (l : Rat) :
    ∃ u fs gs, es = fs++gs ∧ Crossing I a R l x u y fs gs := by
  induction tr with
  | nil =>
    exact ⟨_,[],[],rfl,.nil _,.nil _,fun z m ne => (ne (List.mem_singleton.mp m)).elim,
      fun h => (h rfl).elim,.inr rfl⟩
  | @cons v x y es tr ih =>
    by_cases reached : l ≤ I.d a x
    · exact ⟨x,[],_,rfl,.nil _,.cons tr,fun z m ne => (ne (List.mem_singleton.mp m)).elim,
        fun h => (h rfl).elim,.inl reached⟩
    have low := Rat.not_le.mp reached
    obtain ⟨u,fs,gs,rfl,h⟩ := ih sm.2
    refine ⟨u,(x,v)::fs,gs,rfl,.cons h.left,h.right,?_,fun _ => ⟨low,?_⟩,h.stop⟩
    · intro z m ne
      rcases List.mem_cons.mp m with rfl|m
      · exact low
      exact h.before z m ne
    by_cases empty : fs = []
    · have first := h.left
      rw [empty] at first
      cases first
      have d : I.d a v - I.d a x ≤ 6*R := sm.1
      grind
    exact (h.bound empty).2

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
