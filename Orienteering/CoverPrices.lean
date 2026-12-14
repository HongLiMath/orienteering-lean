import Orienteering.EarlyPrices

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Batch
variable {p : Nat} {D : Rat} {jobs : List (Group V)} {j k : Group V}
  {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}


variable {t : Rat} {cover : List V}

def excludedAt (I : Instance V) (jobs : List (Group V)) (walks : Group V → List (V × V))
    (b : Block V) := jobs.any (excluded I walks b) = true

omit [DecidableEq V] in
theorem charge_pos (F : Block V → Prop) (x : V) (b : Block V) : 0 ≤ chargedAt F x b := by
  unfold chargedAt
  split
  · exact b.pos
  exact Rat.le_refl

omit [DecidableEq V] in
theorem one_loss (h : excludedAt I jobs walks b → 0 < b.weight → ∃ v ∈ cover, b.mask v) :
    loss I jobs walks b ≤
      2 * total (fun v => chargedAt (excludedAt I jobs walks) v b) cover := by
  let F := excludedAt I jobs walks
  unfold loss
  split
  · next yes =>
    by_cases pp : 0 < b.weight
    · obtain ⟨v,m,mv⟩ := h yes pp
      have le := one_le cover (f := fun x => chargedAt F x b) (fun _ _ => charge_pos ..) m
      have eq : chargedAt F v b = b.weight := by unfold chargedAt; exact if_pos ⟨yes,mv⟩
      simp only [eq] at le
      exact Rat.mul_le_mul_of_nonneg_left le (by decide)
    have h0 := total_nonneg cover (f := fun v => chargedAt (excludedAt I jobs walks) v b)
      (fun _ _ => charge_pos ..)
    grind
  exact Rat.mul_nonneg (by decide) (total_nonneg cover (fun _ _ => charge_pos ..))

/-- Each missed block contains a listed vertex and separates a pair
already merged at time t. Sum its price on just one such chain. -/
theorem covered (pos : 0 ≤ lam) (tp : 0 ≤ t)
    (early : ∀ b ∈ increments (run I A lam).periods, excludedAt I jobs walks b →
      Divides (sample I A lam t) b)
    (hit : ∀ b ∈ increments (run I A lam).periods, excludedAt I jobs walks b →
      0 < b.weight → ∃ v ∈ cover, b.mask v) :
    missed I (run I A lam).periods jobs walks ≤ 2*((cover.length : Rat)*t) := by
  let fs := (run I A lam).periods
  let F := excludedAt I jobs walks
  have first := Prune.Path.compare_sum _ _ (increments fs) (fun b m => one_loss (hit b m))
  rw [total_scale,swap (increments fs) cover (fun b v => chargedAt F v b)] at first
  have each (v : V) : total (chargedAt F v) (increments fs) ≤ t :=
    early_bound (Growth.initial I A pos) tp early v
  have le (xs : List V) : total (fun v => total (chargedAt F v) (increments fs)) xs ≤
      (xs.length : Rat)*t := by
    induction xs with
    | nil => change (0 : Rat) ≤ 0*t; grind
    | cons v xs ih =>
      rw [total,List.length_cons,Rat.natCast_add]
      have := each v
      grind
  exact Rat.le_trans first (Rat.mul_le_mul_of_nonneg_left (le cover) (by decide))

omit [DecidableEq V] in
theorem actual_crossing (pos : 0 < load b es) :
    ∃ e ∈ es, b.mask e.1 ≠ b.mask e.2 := by
  apply Classical.byContradiction
  intro no
  have z : load b es = 0 := by
    refine Eq.trans ?_ (Prune.sum_zero es)
    apply congr_total
    intro e m
    unfold crosses
    split
    · rfl
    next neq => exact False.elim (no ⟨e,m,neq⟩)
  grind

omit [DecidableEq V] in
theorem early_merged (merged : ∀ j ∈ jobs, ∀ e ∈ walks j, s.rep e.1 = s.rep e.2)
    (bad : excludedAt I jobs walks b) : Divides s b := by
  obtain ⟨j,m,k⟩ := List.any_eq_true.mp bad
  have pos : 0 < load b (walks j) := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp k).1
  obtain ⟨e,n,neq⟩ := actual_crossing pos
  exact ⟨_,_,merged _ m _ n,neq⟩


end Batch

end Orienteering.Discount
