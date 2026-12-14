import Orienteering.ParamClose

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {b c : State V} {e d : Rat}


/-- A time-bounded execution together with the price charged to g.
The cost remains a sum of periods even when an event is simultaneous. -/
inductive Drive (I : Instance V) (A : V → Bool) (g : Region V → Rat) :
    Nat → State V → Rat → Rat → Prop where
  | finish {s t} (sp : Span I A s t) (clear : Clear I (s.advance I t)) :
      Drive I A g 0 s t (period s t g)
  | more {n s t d q p} (sp : Span I A s d) (le : d ≤ t)
      (move : Action I (s.advance I d) q) (tail : Drive I A g n q (t-d) p) :
      Drive I A g (n+1) s t (period s d g + p)

theorem period_tail (I : Instance V) (s : State V) (t d : Rat) (g : Region V → Rat) :
    period (s.advance I d) (t-d) g = period s t g - period s d g := by
  rw [rate_scale,rate_scale,rate_scale]
  change (t-d) * rate s g = _
  grind

theorem rest_finish (sp : Span I A s t) (cl : Clear I (s.advance I t))
    (lo : 0 ≤ u) (le : u ≤ t) (g : Region V → Rat) :
    Drive I A g 0 (s.advance I u) (t-u) (period s t g - period s u g) := by
  rw [← period_tail I s]
  apply Drive.finish (sp.back lo le)
  rw [advance_add,show u+(t-u) = t by grind]
  exact cl

theorem rest_more {p : Rat} (sp : Span I A s d) (bound : d ≤ t)
    (move : Action I (s.advance I d) q) (tail : Drive I A g n q (t-d) p)
    (lo : 0 ≤ u) (le : u ≤ d) :
    Drive I A g (n+1) (s.advance I u) (t-u) (period s d g + p - period s u g) := by
  rw [show period s d g + p - period s u g = period s d g - period s u g + p by grind,
    ← period_tail I s]
  refine Drive.more (q := q) (sp.back lo le) (by grind) ?_ ?_
  · rw [advance_add,show u+(d-u) = d by grind]
    exact move
  · rw [show t-u-(d-u) = t-d by grind]
    exact tail

variable {fs : List (Frame V)}

theorem finished (a : Sound I A s) (stop : next I s = none) (fixed : A x = true)
    (w : Weights g) (nonneg : 0 ≤ t) : Drive I A g 0 s t 0 := by
  obtain ⟨sp,cl⟩ := terminal_span a stop fixed nonneg
  have path := Drive.finish (g := g) sp cl
  rwa [rate_scale,final_rate a stop fixed w,Rat.mul_zero] at path

theorem simulate_drive (h : History I A lam fs s) (fuel : s.rank ≤ n)
    (fixed : A x = true) (w : Weights g) (bound : ∀ y, I.d x y ≤ t) :
    ∃ k ≤ n, Drive I A g k s (t - time fs) (prices (simulate I s n).periods g) := by
  induction n generalizing fs s with
  | zero =>
    have stop : next I s = none := by
      cases e : next I s with
      | none => rfl
      | some o => have := rank_drop h.sound e; omega
    have := h.deadline fixed bound
    exact ⟨0,Nat.le_refl _,finished h.sound stop fixed w (by grind)⟩
  | succ n ih =>
    rw [simulate]
    split
    · next e =>
      have := h.deadline fixed bound
      exact ⟨0,Nat.zero_le _,finished h.sound e fixed w (by grind)⟩
    · next o ok =>
      have next := History.event h ok
      have lt := rank_drop h.sound ok
      obtain ⟨k,small,later⟩ := ih next (by omega)
      have deadline := next.deadline fixed bound
      rw [time_next] at deadline later
      rw [show t-(time fs+o.1) = t-time fs-o.1 by grind] at later
      exact ⟨k+1,by omega,Drive.more (whole_span h.sound ok) (by grind) (action_of_next ok) later⟩

theorem run_drive (pos : 0 ≤ lam) (fixed : A x = true) (w : Weights g)
    (bound : ∀ y, I.d x y ≤ t) :
    ∃ k ≤ 3*I.vertices.length,
      Drive I A g k (start I A lam) t (prices (run I A lam).periods g) := by
  have init : History I A lam [] (start I A lam) := .beginRun pos
  have fuel : (start I A lam).rank ≤ 3*I.vertices.length := by simp only [State.rank,start]; omega
  have r := simulate_drive init fuel fixed w bound
  rw [show t-time ([] : List (Frame V)) = t by change t-0 = t; grind] at r
  exact r

end Orienteering.Growth.Param
