import Orienteering.BandAxisSliceAdvance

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

variable {fee : Rat} {o : List V}

variable {N : Nat}


def widthFor (R : Rat) (k : Nat) := Band.reach R (32*R) k

/- Failure to find a quiet boundary provides an entire list of
separated deviations inside a bounded projection range. -/
omit [DecidableEq V] in
theorem cluster (pos : 0 < R) (k : Nat)
    (busy : ¬ Available I a R β (widthFor R k) vs) :
    ∃ b qs, Band.Selection I a R vs qs ∧ qs.length = k ∧
      (k:Rat)*β ≤ Transport.span I qs ∧
      ∀ e ∈ qs, b ≤ I.d a e.1 ∧ I.d a e.1 ≤ b+widthFor R k := by
  have h : ∃ t, ¬ ∃ l, t ≤ l ∧ l ≤ t+widthFor R k ∧ Quiet I a β (32*R) l vs := by
    apply Classical.byContradiction
    intro no
    exact busy (fun t => Classical.byContradiction fun n => no ⟨t,n⟩)
  obtain ⟨t,miss⟩ := h
  rcases quiet_or_many (I := I) (a := a) (vs := vs) (t := β) pos
      (by grind : 0 ≤ 32*R) t k with ok|⟨qs,sel,sz,big,range⟩
  · exact (miss ok).elim
  have gain := Band.sum_lower big
  rw [sz] at gain
  refine ⟨t-32*R,qs,sel,sz,gain,fun e m => ?_⟩
  unfold widthFor
  have := range e m
  grind

omit [DecidableEq V] in
theorem quiet_at (cap : Strip.Limited I a β vs) (R t : Rat) :
    Quiet I a β (32*R) t vs := by
  intro e m
  obtain ⟨p,h,big⟩ := significant_iff.mp m
  exact (Rat.not_le.mpr big (cap e p h)).elim

omit [DecidableEq V] in
theorem Slice.selection (S : Slice I a R l r x u v w y fs hs ts gs) (sel : Band.Selection I a R (chain x (fs++(hs++(ts++gs)))) qs)
    (enclosed : ∀ e ∈ qs, l ≤ I.d a e.1 ∧ I.d a e.2+R < r) :
    Band.Selection I a R (chain u hs) qs :=
  ⟨fun e m => S.in_window (sel.mem e m) (enclosed e m).1 (enclosed e m).2,sel.bad,sel.spaced⟩

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
