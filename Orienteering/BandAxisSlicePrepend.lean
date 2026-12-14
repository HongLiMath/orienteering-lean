import Orienteering.BandAxisSliceCover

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


def prepend (x u v w : V) (fs ts : Pairs V) (h : Carve.Plan V) (qs : Pairs V)
    (ps : List (Part V)) :=
  putGap x u fs (.win u h qs :: putGap v w ts ps)

omit [DecidableEq V] in
theorem prepend_data (x u v w : V) (fs ts : Pairs V) (h : Carve.Plan V)
    (qs : Pairs V) (ps : List (Part V)) :
    let bs := prepend x u v w fs ts h qs ps
    bs.length ≤ ps.length+3 ∧ windows bs = windows ps + 1 ∧
    reversals bs = qs ++ reversals ps ∧ links bs = h.links ++ links ps := by
  cases fs <;> cases ts <;> simp [prepend,putGap,windows,reversals,links] <;> omega

theorem roots_inside (h : Sequence c I a g w y gs ps ds n) (m : z ∈ centres ps) :
    z ∈ chain w gs ∧ gs ≠ [] := by
  induction h with
  | done => exact (List.not_mem_nil m).elim
  | gap tr ne _ ih =>
    exact ⟨(chain_right tr _).subset (ih m).1,by simp [ne]⟩
  | win p _ _ ih =>
    refine ⟨?_,by simp [p.nonempty]⟩
    rcases List.mem_append.mp m with start|later
    · exact (chain_left ..).subset (p.fixed.pins (List.mem_append.mpr (.inl start)))
    exact (chain_right p.fixed.path _).subset (ih later).1

theorem Slice.prepend (S : Slice I a R l r x u v w y fs hs ts gs) (gp : 8*g < 5*R)
    (head : OneWindow c I a g u v qs hs plan₀ K)
    (tail : Sequence c I a g w y gs ps ds n) :
    Sequence c I a g x y (fs++(hs++(ts++gs))) (Blocks.prepend x u v w fs ts plan₀ qs ps)
      (hs++ds) (K+n) := by
  apply Sequence.put _ S.start.left
  refine .win head ?_ (tail.put S.next.left)
  intro z mz z' m
  rw [(put_eq v w ts ps).2.2.1] at m
  obtain ⟨k,ne⟩ := roots_inside tail m
  exact S.apart gp ne mz k

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
