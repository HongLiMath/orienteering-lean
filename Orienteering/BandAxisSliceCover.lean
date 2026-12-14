import Orienteering.BandAxisSliceIncident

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


omit [DecidableEq V] in
theorem nonnegative_span (I : Instance V) (qs : Pairs V) : 0 ≤ Transport.span I qs :=
  total_nonneg _ (fun _ _ => I.nonneg ..)

omit [DecidableEq V] in
theorem Slice.stored (S : Slice I a R l r x u v w y fs hs ts gs) (small : β ≤ γ)
    (pre : ∀ e ∈ significant I a γ (chain x (fs++(hs++(ts++gs)))), l+32*R ≤ I.d a e.1)
    (clear : Quiet I a β (32*R) r (chain x (fs++(hs++(ts++gs)))))
    (best : ∀ e ∈ significant I a γ (chain u hs), I.d e.1 e.2 ≤ Transport.span I qs)
    (tail : Stored I a γ w gs ds es) :
    Stored I a γ x (fs++(hs++(ts++gs))) (hs++ds) (qs++es) := by
  intro e m
  have pos := S.pos
  have d := S.lim _ (significant_iff.mp m).1 (significant_iff.mp m).2.1
  have s := pre e m
  have parts := S.sides s small clear m
  have zero := nonnegative_span I qs
  have nn := nonnegative_span I es
  rw [span_add]
  rcases parts with ⟨low,mem⟩|⟨high,mem⟩
  · refine ⟨by have := best e mem; grind,fun f mf h => ?_⟩
    rcases S.incident mf h d s (.inl low) with ⟨k,_⟩|⟨_,k⟩
    · exact List.mem_append.mpr (.inl k)
    grind
  obtain ⟨le,h⟩ := tail e mem
  refine ⟨by grind,fun f mf p => ?_⟩
  rcases S.incident mf p d s (.inr high) with ⟨_,k⟩|⟨k,_⟩
  · grind
  exact List.mem_append.mpr (.inr (h f k p))

theorem least {U : Type} (p : U → Rat) (vs : List U) (ne : vs ≠ []) :
    ∃ u ∈ vs, ∀ v ∈ vs, p u ≤ p v := by
  induction vs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs; exact ⟨x,.head _,by simp [Rat.le_refl]⟩
    obtain ⟨u,m,h⟩ := ih empty
    rcases (Rat.le_total : p u ≤ p x ∨ p x ≤ p u) with l|r
    · exact ⟨u,.tail _ m,List.forall_mem_cons.mpr ⟨l,h⟩⟩
    exact ⟨x,.head _,List.forall_mem_cons.mpr ⟨Rat.le_refl,fun v z => Rat.le_trans r (h v z)⟩⟩

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
