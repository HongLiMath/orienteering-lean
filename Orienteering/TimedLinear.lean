import Orienteering.TimedWindow

namespace Orienteering.Growth.Param.Timed

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x y : V} {g : Region V → Rat} {t u z η lam : Rat} {m n k : Nat}
  {fs gs : List (Frame V)} {i j : V} {l r limit : Rat} {js : List Job}

variable {a b : Region V → Rat} {c : Rat}

structure Signed (g : Region V → Rat) (c : Rat) : Prop where
  pos : 0 < c
  zero : g full = 0
  bounded : ∀ D, -c ≤ g D ∧ g D ≤ c

omit [DecidableEq V] in
theorem Signed.split (h : Signed g c) :
    ∃ a b, Weights a ∧ Weights b ∧ ∀ D, g D = c * (a D - b D) := by
  let a := fun D => if 0 ≤ g D then g D / c else 0
  let b := fun D => if 0 ≤ g D then 0 else -g D / c
  have size (r : Rat) (lo : 0 ≤ r) (hi : r ≤ c) : 0 ≤ r/c ∧ r/c ≤ 1 := by
    have eq : r / c * c = r := Rat.div_mul_cancel (Rat.ne_of_gt h.pos)
    exact ⟨Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul,eq]; exact lo) h.pos,
      Rat.le_of_mul_le_mul_right (by rw [Rat.one_mul,eq]; exact hi) h.pos⟩
  refine ⟨a,b,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · unfold a
    rw [h.zero,if_pos Rat.le_refl]
    have m : 0 / c * c = 0 := Rat.div_mul_cancel (Rat.ne_of_gt h.pos)
    exact Rat.le_antisymm
      (Rat.le_of_mul_le_mul_right (by rw [m,Rat.zero_mul]; exact Rat.le_refl) h.pos)
      (Rat.le_of_mul_le_mul_right (by rw [m,Rat.zero_mul]; exact Rat.le_refl) h.pos)
  · intro D
    unfold a
    split
    · next p => exact size _ p (h.bounded D).2
    exact ⟨Rat.le_refl,by decide⟩
  · unfold b
    rw [h.zero,if_pos Rat.le_refl]
  · intro D
    unfold b
    split
    · exact ⟨Rat.le_refl,by decide⟩
    have := h.bounded D
    exact size _ (by grind) (by grind)
  intro D
  unfold a b
  by_cases pos : 0 ≤ g D
  · rw [if_pos pos,if_pos pos,Rat.mul_comm]
    have eq : g D / c * c = g D := Rat.div_mul_cancel (Rat.ne_of_gt h.pos)
    grind
  rw [if_neg pos,if_neg pos]
  have eq : -g D / c * c = -g D := Rat.div_mul_cancel (Rat.ne_of_gt h.pos)
  grind

theorem linear_period (h : ∀ D, g D = c * (a D - b D)) (s : State V) (t : Rat) :
    period s t g = c * (period s t a - period s t b) := by
  unfold period
  rw [← sum_sub,← total_scale]
  apply congr_total
  intro r _
  rw [h]
  grind

theorem linear_prices (h : ∀ D, g D = c * (a D - b D)) (fs : List (Frame V)) :
    prices fs g = c * (prices fs a - prices fs b) := by
  unfold prices
  rw [← sum_sub,← total_scale]
  exact congr_total _ (fun _ _ => linear_period h _ _)

theorem linear_amount (h : ∀ D, g D = c * (a D - b D)) (I : Instance V) (A : V → Bool)
    (lam t : Rat) : amount I A lam t g = c * (amount I A lam t a - amount I A lam t b) := by
  unfold amount
  generalize start I A lam = s
  generalize 3 * I.vertices.length = n
  induction n generalizing s t with
  | zero => exact linear_period h _ _
  | succ n ih =>
    rw [front,front,front]
    cases e : next I s with
    | none => exact linear_period h _ _
    | some o =>
      by_cases le : o.1 ≤ t
      · simp only [if_pos le,linear_period h,ih]
        grind
      simp only [if_neg le,linear_period h]

theorem linear_mixed (h : ∀ D, g D = c * (a D - b D)) (I : Instance V) (A : V → Bool)
    (l r η : Rat) (k : Nat) :
    mixed I A l r η k g = c * (mixed I A l r η k a - mixed I A l r η k b) := by
  unfold mixed
  rw [linear_amount h,linear_prices h,linear_amount h]
  grind

theorem signed_left (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (mk : k ≤ m) (w : Signed g c) :
    prices (run I A l).periods g ≤ mixed I A l r η k g + 2*c*tolerance I.vertices.length η := by
  obtain ⟨a,b,ha,hb,eq⟩ := w.split
  have p := Rat.le_of_lt w.pos
  have low := Rat.mul_le_mul_of_nonneg_left (mixed_left here pair fixed mesh cover mk ha).1 p
  have high := Rat.mul_le_mul_of_nonneg_left (mixed_left here pair fixed mesh cover mk hb).2 p
  rw [linear_prices eq,linear_mixed eq]
  grind

end Orienteering.Growth.Param.Timed
