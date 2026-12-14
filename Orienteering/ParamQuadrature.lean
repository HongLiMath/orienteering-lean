import Orienteering.ParamRate

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

/-- Sum the growth rates at mesh points. The offset u is the absolute
time of the current state, not the remaining simulation time. -/
def estimate (I : Instance V) (g : Region V → Rat) (η : Rat) (m : Nat)
    (s : State V) (u : Rat) (n : Nat) :=
  total (fun k : Nat =>
    if u ≤ (k : Rat)*η then rate (probe I s ((k : Rat)*η-u) n) g * η else 0) (List.range m)

def massBefore (η t b : Rat) := if b < t then η else 0

theorem split_sample {o : Offer V} (ok : next I s = some o) (pos : 0 ≤ o.1)
    (b u η : Rat) (n : Nat) (g : Region V → Rat) :
    (if u ≤ b then rate (probe I s (b-u) (n+1)) g * η else 0) =
      rate s g * massBefore η (u+o.1) b - rate s g * massBefore η u b +
      (if u+o.1 ≤ b then rate (probe I (step I s o) (b-(u+o.1)) n) g * η else 0) := by
  have eq (t) : rate (s.advance I t) g = rate s g := rfl
  unfold massBefore
  by_cases low : u ≤ b
  · rw [if_pos low,if_neg (Rat.not_lt.mpr low),probe,ok]
    by_cases done : u+o.1 ≤ b
    · have le : o.1 ≤ b-u := by grind
      simp only [if_pos done,if_neg (Rat.not_lt.mpr done),if_pos le]
      rw [show b-u-o.1 = b-(u+o.1) by grind]
      grind
    · have gt : ¬ o.1 ≤ b-u := by grind
      simp only [if_neg done,if_pos (Rat.not_le.mp done),if_neg gt,eq]
      grind
  · have notDone : ¬u+o.1 ≤ b := by grind
    rw [if_neg low,if_neg notDone,if_pos (Rat.not_le.mp low),if_pos (Rat.not_le.mp notDone)]
    grind

theorem estimate_next {o : Offer V} (ok : next I s = some o) (pos : 0 ≤ o.1)
    (u η : Rat) (n m : Nat) (g : Region V → Rat) :
    estimate I g η m s u (n+1) =
      (ticks η m (u+o.1) - ticks η m u) * rate s g +
      estimate I g η m (step I s o) (u+o.1) n := by
  have diff (a b c : Rat) : a*(b-c) = a*b-a*c := by grind
  unfold estimate ticks
  rw [Rat.mul_comm _ (rate s g),diff,← total_scale,← total_scale,← sum_sub,← Prune.Path.add_sum]
  exact congr_total _ (fun k _ => split_sample ok pos _ _ _ _ _)

theorem estimate_stop (a : Sound I A s) (stop : next I s = none) (fixed : A x = true)
    (w : Weights g) (u η : Rat) (n m : Nat) : estimate I g η m s u n = 0 := by
  refine Eq.trans (congr_total _ ?_) (sum_zero _)
  intro k _
  split
  · have eq : probe I s ((k : Rat)*η-u) n = s.advance I ((k : Rat)*η-u) := by
      cases n <;> simp [probe,stop]
    rw [eq]
    change rate s g * η = 0
    rw [final_rate a stop fixed w,Rat.zero_mul]
  rfl

theorem estimate_initial (I : Instance V) (A : V → Bool) (lam η : Rat)
    (g : Region V → Rat) (m : Nat) (step : 0 ≤ η) :
    estimate I g η m (start I A lam) 0 (3*I.vertices.length) =
      total (fun k : Nat => rate (sample I A lam ((k : Rat)*η)) g * η) (List.range m) := by
  apply congr_total
  intro k _
  have nn : 0 ≤ (k : Rat)*η := Rat.mul_nonneg Rat.natCast_nonneg step
  rw [if_pos nn,show (k : Rat)*η-0 = (k : Rat)*η by grind]
  rfl

theorem duration_error (step : 0 ≤ η) (pos : 0 ≤ u) (len : 0 ≤ t)
    (cover : u+t ≤ (m : Rat)*η) {r a : Rat} (nonneg : 0 ≤ r) (bound : r ≤ a) :
    let cost := (ticks η m (u+t) - ticks η m u) * r
    t*r ≤ cost + η*a ∧ cost ≤ t*r + η*a := by
  obtain ⟨p,q⟩ := ticks_bounds (m := m) step pos (by grind)
  obtain ⟨h,k⟩ := ticks_bounds (m := m) step (show 0 ≤ u+t by grind) cover
  have left : t ≤ (ticks η m (u+t) - ticks η m u)+η := by grind
  have right : ticks η m (u+t) - ticks η m u ≤ t+η := by grind
  have := Rat.mul_le_mul_of_nonneg_right left nonneg
  have := Rat.mul_le_mul_of_nonneg_right right nonneg
  have := Rat.mul_le_mul_of_nonneg_left bound step
  grind

theorem nonnegative_time {fs : List (Frame V)} (h : History I A lam fs s) : 0 ≤ time fs := by
  induction h with
  | beginRun => exact Rat.le_refl
  | event prev ok ih =>
    rw [time_next]
    have := delay prev.sound ok
    grind

end Orienteering.Growth.Param
