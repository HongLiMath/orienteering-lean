import Orienteering.TimedParts

namespace Orienteering.Growth.Param.Timed

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x y : V} {g : Region V → Rat} {t u z η lam : Rat} {m n k : Nat}
  {fs gs : List (Frame V)} {i j : V} {l r limit : Rat} {js : List Job}

open Completion.Restricted
variable {fee : Frame V → Rat} {c : Rat}

theorem last_part (h : Sound I A s) (fuel : s.rank ≤ n) (fixed : A x = true)
    (zero : g full = 0) (pos : 0 ≤ t)
    (bound : ∀ d ∈ (simulate I s n).periods, 0 ≤ fee d ∧ (Later (probe I s t n) d.before →
      period d.before d.move.1 g ≤ fee d)) :
    prices (simulate I s n).periods g - front I g s t n ≤ total fee (simulate I s n).periods := by
  induction n generalizing s t with
  | zero =>
    have stop : next I s = none := by
      cases e : next I s with
      | none => rfl
      | some o => have := rank_drop h e; omega
    rw [front,terminal h stop fixed zero]
    change (0 : Rat) - 0 ≤ 0
    grind
  | succ n ih =>
    rw [simulate] at bound ⊢
    rw [front]
    cases e : next I s with
    | none =>
      rw [terminal h e fixed zero]
      change (0 : Rat) - 0 ≤ 0
      grind
    | some o =>
      rw [e,probe,e] at bound
      by_cases le : o.1 ≤ t
      · simp only [if_pos le] at bound
        have lt := rank_drop h e
        have more := ih (s := step I s o) (t := t-o.1) (h.step e) (by omega)
          (by grind) (fun d m => bound d (.tail _ m))
        have nn : 0 ≤ fee ⟨s,o⟩ := (bound _ (.head _)).1
        simp only [if_pos le,prices,total] at more ⊢
        grind
      simp only [if_neg le] at bound
      have init := bound ⟨s,o⟩ (.head _)
      have old : period s o.1 g ≤ fee ⟨s,o⟩ := init.2 (fun _ _ a => a)
      have cut := portion s init.1 (show 0 ≤ o.1-t by grind) (show o.1-t ≤ o.1 by grind) old
      have first : period s o.1 g - period s t g ≤ fee ⟨s,o⟩ := by
        rw [rate_scale] at cut
        rw [rate_scale,rate_scale]
        grind
      have rest : prices (simulate I (step I s o) n).periods g ≤
          total fee (simulate I (step I s o) n).periods := by
        apply Prune.Path.compare_sum
        exact fun d m => (bound d (.tail _ m)).2 (fun _ _ a =>
          Completion.Virtual.later I (step I s o) n d m (coarser I s o a))
      simp only [if_neg le,prices,total] at rest ⊢
      grind

/-- Each price comparison may use a different family of groups on
the two sides of the switch. Only the signed coefficient g is shared. -/
theorem switch_bound (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (mk : k ≤ m) (w : Signed g c) (left right : Frame V → Rat)
    (lo : ∀ d ∈ (run I A l).periods, 0 ≤ left d ∧
      (Later d.before (sample I A l ((k : Rat)*η)) → period d.before d.move.1 g ≤ left d))
    (hi : ∀ d ∈ (run I A r).periods, 0 ≤ right d ∧
      (Later (sample I A r (((k+1 : Nat) : Rat)*η)) d.before → period d.before d.move.1 g ≤ right d)) :
    prices (run I A l).periods g ≤
      total left (run I A l).periods + total right (run I A r).periods +
      2*c*tolerance I.vertices.length η := by
  have gap := local_gap here pair
  have size (a : Rat) : (start I A a).rank ≤ 3*I.vertices.length := by
    simp only [State.rank,start]; omega
  have a := first_part (initial I A gap.low) (size l) fixed w.zero
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) mesh) lo
  have b := last_part (initial I A (Rat.le_trans gap.low gap.order)) (size r) fixed w.zero
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := k+1)) mesh) hi
  have le := signed_left here pair fixed mesh cover mk w
  unfold mixed amount run at le
  unfold run
  grind

end Orienteering.Growth.Param.Timed
