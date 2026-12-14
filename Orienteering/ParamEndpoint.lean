import Orienteering.ParamContinuity

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {b c : State V} {e d : Rat}


variable {l r a : Rat}

/-- Approach the two endpoints from the interior with rational arguments.
The choices below are used to derive a contradiction, never in the grid. -/
theorem small_step (width : l < r) (pos : 0 < e) (factor : 0 ≤ a) :
    ∃ d : Rat, 0 < d ∧ l+d ≤ r-d ∧ d*a+d*a < e := by
  let k := a+a+1
  have kp : 0 < k := by unfold k; grind
  have eq : e/k*k = e := Rat.div_mul_cancel (Rat.ne_of_gt kp)
  have up : 0 < e/k := by
    apply Rat.not_le.mp
    intro no
    have := Rat.mul_le_mul_of_nonneg_right no (show 0 ≤ k by grind)
    rw [eq,Rat.zero_mul] at this
    grind
  let d := cap ((r-l)/2) (e/k)
  have two := half (r-l)
  have h : 0 < d ∧ d ≤ (r-l)/2 ∧ d ≤ e/k := by unfold d cap; split <;> grind
  have le := Rat.mul_le_mul_of_nonneg_right h.2.2 (show 0 ≤ k by grind)
  rw [eq] at le
  unfold k at le
  rw [Rat.mul_add,Rat.mul_add] at le
  exact ⟨d,h.1,by grind,by grind⟩

theorem closure {f : Rat → Rat} (width : l < r) (pos : 0 ≤ a)
    (inside : ∀ u v, l < u → u ≤ v → v < r → f u ≤ f v + e)
    (left : ∀ u, l < u → f l ≤ f u + (u-l)*a)
    (right : ∀ v, l < v → v < r → f v ≤ f r + (r-v)*a) :
    f l ≤ f r + e := by
  apply Rat.not_lt.mp
  intro bad
  obtain ⟨d,low,le,small⟩ := small_step width (show 0 < f l-f r-e by grind) pos
  have x := left (l+d) (by grind)
  have y := right (r-d) (by grind) (by grind)
  have mid := inside _ _ (by grind) le (by grind)
  rw [show l+d-l = d by grind] at x
  rw [show r-(r-d) = d by grind] at y
  grind

variable {js : List Job} {limit : Rat}

theorem error_pos (n : Nat) (mesh : 0 ≤ η) : 0 ≤ error n η :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg mesh Rat.natCast_nonneg)

/-- A bound at the actual records, including ties at either endpoint. -/
theorem endpoint_prices (here : job I A ∈ js)
    (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (w : Weights g) :
    Dist (prices (run I A l).periods g) (prices (run I A r).periods g)
      (2 * error I.vertices.length η) := by
  have h := local_gap here pair
  have low := h.low
  have le := h.order
  by_cases eq : l = r
  · subst r
    have := error_pos I.vertices.length mesh
    unfold Dist
    grind
  have width : l < r := by grind
  let f := fun z => prices (run I A z).periods g
  have left (u) (lo : l < u) : Dist (f l) (f u) ((u-l)*scale I) :=
    continuous_prices I fixed w low (by grind)
  have right (v) (lo : l < v) (hi : v < r) : Dist (f v) (f r) ((r-v)*scale I) :=
    continuous_prices I fixed w (by grind) (by grind)
  have mid (u v) (lo : l < u) (le : u ≤ v) (hi : v < r) :
      Dist (f u) (f v) (2 * error I.vertices.length η) :=
    price_distance here pair fixed mesh cover lo le hi w
  constructor
  · exact closure (f := f) width (scale_pos I)
      (fun u v a b c => (mid u v a b c).1) (fun u a => (left u a).1)
      (fun v a b => (right v a b).1)
  · have rev := closure (f := fun y => -f y) (e := 2 * error I.vertices.length η)
      width (scale_pos I)
      (by intro u v a b c; have := (mid u v a b c).2; grind)
      (by intro u a; have := (left u a).2; grind)
      (by intro v a b; have := (right v a b).2; grind)
    change f r ≤ f l + _
    grind

end Orienteering.Growth.Param
