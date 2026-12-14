import Orienteering.BandAxisSliceList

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


/-- When all significant deviations have been covered, any of them
can be used in the saving bound. Stopping early gives one large
reversal in each of the prescribed number of windows. -/
structure Scan (c : Parameters) (I : Instance V) [DecidableEq V] (a : V)
    (g R β γ fee : Rat) (K N : Nat) (vs : List V) (x y : V)
    (es : Pairs V) (ps : List (Part V)) (ds : Pairs V) : Prop extends
      WindowList c I a g R β fee K vs x y es ps ds where
  count : windows ps ≤ N
  gain : (windows ps:Rat)*γ ≤ Transport.span I (reversals ps)
  finish : windows ps = N ∨ Stored I a γ x es ds (reversals ps)

theorem no_pick (tr : Trail x y es)
    (stop : 0 = N ∨ significant I a γ (chain x es) = []) :
    Scan c I a g R β γ fee K N vs x y es (putGap x y es []) [] := by
  have zero := (put_eq x y es []).2.1
  have nil := (put_eq x y es []).2.2.2.1
  refine ⟨empty_list tr c I a g R β fee K vs,?_,?_,?_⟩
  · rw [zero]; exact Nat.zero_le _
  · rw [nil,zero,windows,reversals,Transport.span,total]; grind
  rw [zero,windows]
  exact stop.imp_right fun h _ m => False.elim (List.not_mem_nil (h ▸ m))

omit [DecidableEq V] in
theorem pick_longest (ne : significant I a γ vs ≠ [])
    (B₀ : Rat) :
    ∃ e, Band.Selection I a B₀ vs [e] ∧ γ ≤ Transport.span I [e] ∧
      ∀ z ∈ significant I a γ vs, I.d z.1 z.2 ≤ Transport.span I [e] := by
  obtain ⟨e,m,high⟩ := least (fun z => -I.d z.1 z.2) _ ne
  obtain ⟨a₁,a₂,h⟩ := significant_iff.mp m
  refine ⟨e,⟨by simpa using a₁,by simpa using a₂,by simp [Transport.Separated]⟩,?_⟩
  rw [Transport.span,total,total,Rat.add_zero]
  exact ⟨Rat.le_of_lt h,fun z mz => by have := high z mz; grind⟩

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
