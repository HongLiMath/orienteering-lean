import Orienteering.ParamQuadrature

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs : List (Frame V)}

theorem roots_bound (h : History I A lam fs s) :
    s.roots.length ≤ I.vertices.length := by
  induction h with
  | beginRun => exact Nat.le_refl _
  | @event fs s o prev ok ih =>
    obtain ⟨d,k⟩ := o
    cases k with
    | deactivate => exact ih
    | join => exact Nat.le_trans (List.length_filter_le _ _) ih

/-- Accumulate one mesh step per event. A zero-duration event contributes
zero on both sides, even if it occurs exactly at a sample time. -/
theorem estimate_bound (h : History I A lam fs s) (fuel : s.rank ≤ n)
    (fixed : A x = true) (w : Weights g) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η) :
    let p := prices (simulate I s n).periods g
    let q := estimate I g η m s (time fs) n
    let e := (n : Rat) * (η * (I.vertices.length : Rat))
    p ≤ q+e ∧ q ≤ p+e := by
  induction n generalizing fs s with
  | zero =>
    have stop : next I s = none := by
      cases e : next I s with
      | none => rfl
      | some o => have := rank_drop h.sound e; omega
    simp only [simulate,prices,total,estimate_stop h.sound stop fixed w]
    grind
  | succ n ih =>
    have pos : 0 ≤ η * (I.vertices.length : Rat) := Rat.mul_nonneg mesh Rat.natCast_nonneg
    simp only [simulate]
    split
    · next e =>
      have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n+1)) pos
      simp only [prices,total,estimate_stop h.sound e fixed w]
      grind
    · next o e =>
      have lt := rank_drop h.sound e
      have tail := History.event h e
      have induct := ih tail (by omega)
      have endTime := tail.deadline fixed cover
      rw [time_next] at endTime
      have len := delay h.sound e
      have upper := Rat.le_trans (rate_bounds s w).2 (Rat.natCast_le_natCast.mpr (roots_bound h))
      have err := duration_error mesh (nonnegative_time h) len endTime (rate_bounds s w).1 upper
      have recPrice : prices (⟨s,o⟩ :: (simulate I (step I s o) n).periods) g =
          o.1 * rate s g + prices (simulate I (step I s o) n).periods g := by
        rw [prices,total,rate_scale]; rfl
      rw [time_next] at induct
      rw [recPrice,estimate_next e len,Rat.natCast_add,Rat.add_mul]
      grind

def approximation (I : Instance V) (A : V → Bool) (lam η : Rat) (m : Nat)
    (g : Region V → Rat) :=
  total (fun k : Nat => rate (sample I A lam ((k : Rat)*η)) g * η) (List.range m)

def error (n : Nat) (η : Rat) := ((3*n : Nat) : Rat) * (η * (n : Rat))

theorem sampled_prices (fixed : A x = true) (w : Weights g) (pos : 0 ≤ lam)
    (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η) :
    let p := prices (run I A lam).periods g
    let q := approximation I A lam η m g
    let e := error I.vertices.length η
    p ≤ q+e ∧ q ≤ p+e := by
  have init : History I A lam [] (start I A lam) := .beginRun pos
  have enough : (start I A lam).rank ≤ 3*I.vertices.length := by
    simp only [State.rank,start]; omega
  have h := estimate_bound init enough fixed w mesh cover
  rw [show time ([] : List (Frame V)) = 0 from rfl,estimate_initial _ _ _ _ _ _ mesh] at h
  exact h

variable {js : List Job} {l r limit : Rat}

/-- One bound for every choice of coefficients in [0,1]. It applies, for
example, to the union of all blocks whose price fell, including blocks
that disappeared. Both multipliers must be strictly inside the range. -/
theorem price_distance (here : job I A ∈ js)
    (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (a : l < u) (b : u ≤ z) (c : z < r) (w : Weights g) :
    let left := prices (run I A u).periods g
    let right := prices (run I A z).periods g
    let loss := 2 * error I.vertices.length η
    left ≤ right + loss ∧ right ≤ left + loss := by
  have low := (local_gap here pair).low
  have p : 0 ≤ u := by grind
  have q := Rat.le_trans p b
  have same : approximation I A u η m g = approximation I A z η m g := by
    apply congr_total
    intro k mem
    have mk := Nat.le_of_lt (List.mem_range.mp mem)
    have agree := partition_agreement here pair fixed mesh mk a b c
    have clock := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) mesh
    obtain ⟨_,_,su⟩ := sample_course I fixed p clock
    obtain ⟨_,_,sz⟩ := sample_course I fixed q clock
    rw [rate_equal su.sound sz.sound agree]
  have leftBound := sampled_prices fixed w p mesh cover
  have rightBound := sampled_prices fixed w q mesh cover
  rw [same] at leftBound
  grind

end Orienteering.Growth.Param
