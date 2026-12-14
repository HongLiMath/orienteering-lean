import Orienteering.TimedLinear
import Orienteering.RestrictedQuota

namespace Orienteering.Growth.Param.Timed

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x y : V} {g : Region V → Rat} {t u z η lam : Rat} {m n k : Nat}
  {fs gs : List (Frame V)} {i j : V} {l r limit : Rat} {js : List Job}

open Completion.Restricted
variable {fee : Frame V → Rat} {c : Rat}

theorem terminal (a : Sound I A s) (stop : next I s = none) (fixed : A x = true)
    (zero : g full = 0) (t : Rat) : period s t g = 0 := by
  have all := together a fixed stop
  refine Eq.trans (congr_total _ ?_) (sum_zero _)
  intro r _
  have eq : s.cell r = full := by
    funext z
    exact propext (iff_of_true ((all z).trans (all r).symm) trivial)
  rw [eq,zero,Rat.zero_mul]

theorem portion (s : State V) {a b : Rat} (nonneg : 0 ≤ c)
    (pos : 0 ≤ a) (le : a ≤ b) (upper : period s b g ≤ c) : period s a g ≤ c := by
  rw [rate_scale] at upper ⊢
  by_cases nn : 0 ≤ rate s g
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right le nn) upper
  have := Rat.mul_nonneg pos (show 0 ≤ -rate s g by grind)
  grind

theorem first_part (h : Sound I A s) (fuel : s.rank ≤ n) (fixed : A x = true)
    (zero : g full = 0) (pos : 0 ≤ t)
    (bound : ∀ d ∈ (simulate I s n).periods, 0 ≤ fee d ∧ (Later d.before (probe I s t n) →
      period d.before d.move.1 g ≤ fee d)) :
    front I g s t n ≤ total fee (simulate I s n).periods := by
  induction n generalizing s t with
  | zero =>
    have stop : next I s = none := by
      cases e : next I s with
      | none => rfl
      | some o => have := rank_drop h e; omega
    rw [front,terminal h stop fixed zero]
    exact Rat.le_refl
  | succ n ih =>
    have later : Later s (probe I s t (n+1)) := fun _ _ eq => Discount.Reserve.probe_keeps I t _ eq
    rw [simulate] at bound ⊢
    rw [front]
    cases e : next I s with
    | none =>
      rw [terminal h e fixed zero]
      exact Rat.le_refl
    | some o =>
      have old : 0 ≤ fee ⟨s,o⟩ ∧ period s o.1 g ≤ fee ⟨s,o⟩ := by
        rw [e] at bound
        exact ⟨(bound _ (.head _)).1,(bound _ (.head _)).2 later⟩
      rw [e,probe,e] at bound
      by_cases le : o.1 ≤ t
      · simp only [if_pos le] at bound
        have lt := rank_drop h e
        have more := ih (s := step I s o) (t := t-o.1) (h.step e) (by omega)
          (by grind) (fun d m => bound d (.tail _ m))
        simp only [if_pos le,total]
        grind
      have nn := total_nonneg (f := fee) (simulate I (step I s o) n).periods
        (fun d m => (bound d (.tail _ m)).1)
      have p := portion s old.1 pos (Rat.le_of_lt (Rat.not_le.mp le)) old.2
      simp only [if_neg le,total]
      grind

end Orienteering.Growth.Param.Timed
