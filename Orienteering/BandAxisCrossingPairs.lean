import Orienteering.BandAxisFirstAbove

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


omit [DecidableEq V] in
theorem first_part (x : V) (fs gs : Pairs V) :
    List.IsInfix (chain x fs) (chain x (fs++gs)) := by
  exact ⟨[],gs.map Prod.snd,by simp [Carve.chain]⟩

omit [DecidableEq V] in
theorem last_part (tr : Trail x u fs) (gs : Pairs V) :
    List.IsInfix (chain u gs) (chain x (fs++gs)) := by
  obtain ⟨l,_,eq,_⟩ := split_chain tr gs
  rw [eq]
  exact List.infix_append_right

omit [DecidableEq V] in
theorem Crossing.late (h : Crossing I a R l x u y fs gs)
    (nd : (chain x (fs++gs)).Nodup) (mem : e ∈ Grid.pairs (chain x (fs++gs)))
    (ge : l ≤ I.d a e.1) : e ∈ Grid.pairs (chain u gs) := by
  obtain ⟨pre,eq,d,_⟩ := split_chain h.left gs
  rw [d] at nd mem
  have out (m : e.1 ∈ pre) : False := by
    have ne : e.1 ≠ u := (List.nodup_append.mp nd).2.2 _ m u (.head _)
    exact Rat.not_le.mpr (h.before _ (by rw [eq]; exact List.mem_append.mpr (.inl m)) ne) ge
  rcases (Strip.pairs_join ..).mp mem with a|b|c
  · exact (out (Band.ends_mem a).1).elim
  · exact b
  exact (out c.1).elim

omit [DecidableEq V] in
theorem Crossing.early (h : Crossing I a R l x u y fs gs) (nn : 0 ≤ R)
    (lim : Strip.Limited I a R (chain x (fs++gs)))
    (mem : e ∈ Grid.pairs (chain x (fs++gs)))
    (lt : I.d a e.2 + R < l) : e ∈ Grid.pairs (chain x fs) := by
  rcases h.stop with ge|rfl
  · have outside (m : e.2 ∈ chain u gs) : False := by
      have b := Strip.right_bound nn (limited_infix lim (last_part h.left gs)) m
      grind
    rw [show chain x (fs++gs) = chain x fs ++ gs.map Prod.snd by simp [Carve.chain]] at mem
    rcases (Strip.pairs_join ..).mp mem with h|h|h
    · exact h
    · exact (outside (.tail _ (Band.ends_mem h).2)).elim
    exact (outside (.tail _ h.2)).elim
  simpa only [List.append_nil] using mem

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
