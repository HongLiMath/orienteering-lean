import Orienteering.TimedFront

namespace Orienteering.Growth.Param.Timed

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x y : V} {g : Region V → Rat} {t u z η lam : Rat} {m n k : Nat}
  {fs gs : List (Frame V)} {i j : V} {l r limit : Rat} {js : List Job}

theorem outside (mesh : 0 ≤ η) (late : (m : Rat)*η < u) (s : State V) (n : Nat) :
    estimate I g η m s u n = 0 := by
  refine Eq.trans (congr_total _ ?_) (sum_zero _)
  intro k mk
  have le := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_of_lt (List.mem_range.mp mk))) mesh
  exact if_neg (by grind)

theorem estimate_front (h : History I A lam fs s) (fuel : s.rank ≤ n)
    (fixed : A x = true) (w : Weights g) (mesh : 0 ≤ η) (cover : time fs ≤ (m : Rat)*η) :
    let p := front I g s ((m : Rat)*η-time fs) n
    let q := estimate I g η m s (time fs) n
    let e := (n : Rat) * (η * (I.vertices.length : Rat))
    p ≤ q+e ∧ q ≤ p+e := by
  induction n generalizing fs s with
  | zero =>
    have stop : next I s = none := by
      cases e : next I s with
      | none => rfl
      | some o => have := rank_drop h.sound e; omega
    simp only [front,rate_scale,final_rate h.sound stop fixed w,estimate_stop h.sound stop fixed w]
    grind
  | succ n ih =>
    have pos : 0 ≤ η * (I.vertices.length : Rat) := Rat.mul_nonneg mesh Rat.natCast_nonneg
    rw [front]
    split
    · next e =>
      have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n+1)) pos
      simp only [rate_scale,final_rate h.sound e fixed w,estimate_stop h.sound e fixed w]
      grind
    next o e =>
      have lt := rank_drop h.sound e
      have tail := History.event h e
      have len := delay h.sound e
      have upper := Rat.le_trans (rate_bounds s w).2 (Rat.natCast_le_natCast.mpr (roots_bound h))
      rw [estimate_next e len,Rat.natCast_add,Rat.add_mul]
      split
      · next le =>
        have limit : time fs + o.1 ≤ (m : Rat)*η := by grind
        have induct := ih tail (by omega) (by rwa [time_next])
        have err := duration_error mesh (nonnegative_time h) len limit (rate_bounds s w).1 upper
        rw [time_next,show (m : Rat)*η-(time fs+o.1) = (m : Rat)*η-time fs-o.1 by grind] at induct
        rw [rate_scale]
        grind
      next late =>
        have late' : (m : Rat)*η < time fs+o.1 := by grind
        have last : time fs + ((m : Rat)*η-time fs) ≤ (m : Rat)*η := by grind
        have err := duration_error mesh (nonnegative_time h) (show 0 ≤ (m : Rat)*η-time fs by grind)
          last (rate_bounds s w).1 upper
        have rest := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) pos
        rw [ticks_all mesh (by grind : (m : Rat)*η ≤ time fs+o.1),
          outside mesh late',rate_scale]
        dsimp only at err
        rw [ticks_all mesh (by grind : (m : Rat)*η ≤ time fs + ((m : Rat)*η-time fs))] at err
        grind

theorem sampled (fixed : A x = true) (w : Weights g) (pos : 0 ≤ lam) (mesh : 0 ≤ η) (m : Nat) :
    Dist (amount I A lam ((m : Rat)*η) g) (approximation I A lam η m g)
      (error I.vertices.length η) := by
  have init : History I A lam [] (start I A lam) := .beginRun pos
  have enough : (start I A lam).rank ≤ 3*I.vertices.length := by
    simp only [State.rank,start]; omega
  have le : time ([] : List (Frame V)) ≤ (m : Rat)*η := Rat.mul_nonneg Rat.natCast_nonneg mesh
  have h := estimate_front init enough fixed w mesh le
  rw [show time ([] : List (Frame V)) = 0 from rfl,show (m : Rat)*η-0 = (m : Rat)*η by grind,estimate_initial _ _ _ _ _ _ mesh] at h
  exact h

end Orienteering.Growth.Param.Timed
