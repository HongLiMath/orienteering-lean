import Orienteering.GrowthSpan

namespace Orienteering.Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

/-- Instantaneous operations, including all ties at a sampled time. -/
inductive Action (I : Instance V) (s : State V) : State V → Prop where
  | merge {x y} (distinct : s.rep x ≠ s.rep y) (tight : s.age x + s.age y = I.d x y) :
      Action I s (s.merge I x y)
  | retire (x) : Action I s (s.retire x)

theorem action_of_next (ok : next I s = some o) :
    Action I (s.advance I o.1) (step I s o) := by
  obtain ⟨t,e⟩ := o
  cases e with
  | deactivate x => exact .retire x
  | join x y =>
    obtain ⟨sep,eq,_⟩ := edge_time (chosen_link ok)
    apply Action.merge (I := I) (s := s.advance I t) (x := x) (y := y) sep
    rw [age_at,age_at]
    unfold State.gap at eq
    grind

/-- This relation is used only for comparison. The program chooses events
with a fixed tie order. The induction can forget that order. -/
inductive Course (I : Instance V) (A : V → Bool) : Nat → State V → Rat → State V → Prop where
  | finish {s t} (sp : Span I A s t) (clear : Clear I (s.advance I t)) :
      Course I A 0 s t (s.advance I t)
  | more {n s t d q z} (sp : Span I A s d) (le : d ≤ t)
      (move : Action I (s.advance I d) q) (tail : Course I A n q (t-d) z) :
      Course I A (n+1) s t z

variable {q z : State V} {d u : Rat} {n : Nat}

theorem Course.clean (h : Course I A n s t z) : Clear I z := by
  induction h with
  | finish _ c => exact c
  | more _ _ _ _ ih => exact ih

theorem Course.sound (h : Course I A n s t z) : Sound I A z := by
  induction h with
  | finish sp => exact sp.last
  | more _ _ _ _ ih => exact ih

theorem remaining_finish (sp : Span I A s t) (cl : Clear I (s.advance I t))
    (lo : 0 ≤ u) (le : u ≤ t) :
    Course I A 0 (s.advance I u) (t-u) (s.advance I t) := by
  have eq : (s.advance I u).advance I (t-u) = s.advance I t := by
    rw [advance_add,show u+(t-u) = t by grind]
  exact eq ▸ Course.finish (sp.back lo le) (by rw [eq]; exact cl)

theorem remaining_more (sp : Span I A s d) (bound : d ≤ t)
    (move : Action I (s.advance I d) q) (tail : Course I A n q (t-d) z)
    (lo : 0 ≤ u) (le : u ≤ d) :
    Course I A (n+1) (s.advance I u) (t-u) z := by
  refine Course.more (q := q) (sp.back lo le) (by grind) ?_ ?_
  · rw [advance_add,show u+(d-u) = d by grind]
    exact move
  · rw [show t-u-(d-u) = t-d by grind]
    exact tail

/-- At equality the event is processed. The next call can process another
event of duration zero, even when no time remains. -/
def probe (I : Instance V) (s : State V) (t : Rat) : Nat → State V
  | 0 => s.advance I t
  | n+1 =>
    match next I s with
    | none => s.advance I t
    | some o =>
      if o.1 ≤ t then probe I (step I s o) (t-o.1) n else s.advance I t

def sample (I : Instance V) (A : V → Bool) (lam t : Rat) :=
  probe I (start I A lam) t (3*I.vertices.length)

theorem probe_course (a : Sound I A s) (fixed : A x = true) (pos : 0 ≤ t)
    (fuel : s.rank ≤ n) : ∃ k ≤ n, Course I A k s t (probe I s t n) := by
  induction n generalizing s t with
  | zero =>
    have stop : next I s = none := by
      cases e : next I s with
      | none => rfl
      | some p => have := rank_drop a e; omega
    obtain ⟨sp,cl⟩ := terminal_span a stop fixed pos
    exact ⟨0,Nat.le_refl _,.finish sp cl⟩
  | succ n ih =>
    rw [probe]
    split
    · next e =>
      obtain ⟨sp,cl⟩ := terminal_span a e fixed pos
      exact ⟨0,Nat.zero_le _,.finish sp cl⟩
    · next p e =>
      have sp := whole_span a e
      split
      · next le =>
        have lt := rank_drop a e
        obtain ⟨k,small,tail⟩ := ih (t := t-p.1) (a.step e) (by grind) (by omega)
        exact ⟨k+1,by omega,.more sp le (action_of_next e) tail⟩
      · next gt =>
        exact ⟨0,Nat.zero_le _,.finish (sp.front pos (by grind)) (sp.clear pos (by grind))⟩

theorem sample_course (I : Instance V) (fixed : A x = true) (nonneg : 0 ≤ lam) (pos : 0 ≤ t) :
    ∃ k ≤ 3*I.vertices.length, Course I A k (start I A lam) t (sample I A lam t) := by
  exact probe_course (initial I A nonneg) fixed pos (by simp only [State.rank,start]; omega)

end Orienteering.Growth
