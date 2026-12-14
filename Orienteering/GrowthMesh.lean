import Orienteering.GrowthCaps

namespace Orienteering.Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {μ limit η w : Rat} {m : Nat}

omit [DecidableEq V] in
theorem intermediate_tick {b c : Rat} (step : 0 ≤ η) (low : 0 ≤ b) (gap : b + η < c)
    (high : c ≤ (m : Rat) * η) : ∃ k : Nat, k ≤ m ∧ b < (k : Rat) * η ∧ (k : Rat) * η < c := by
  induction m with
  | zero =>
    change c ≤ 0 * η at high
    grind
  | succ n ih =>
    by_cases small : c ≤ (n : Rat) * η
    · obtain ⟨k,mk,lo,hi⟩ := ih small
      exact ⟨k,by omega,lo,hi⟩
    refine ⟨n,by omega,?_⟩
    rw [Rat.natCast_add,Rat.add_mul] at high
    grind

/-- A violation of the capped-penalty inequality exhibits a missing
breakpoint for a specific vertex. -/
theorem penalty_tick (nonnegative : 0 ≤ μ) (pos : 0 ≤ w) (step : 0 ≤ η)
    (cover : limit ≤ (m : Rat) * η) (gap : cap (lam*w) limit > cap (μ*w) limit + η) :
    0 < w ∧ ∃ k : Nat, k ≤ m ∧ μ < ((k : Rat) * η) / w ∧ ((k : Rat) * η) / w < lam := by
  have hi : cap (lam*w) limit ≤ limit := by unfold cap; split <;> grind
  have le : cap (lam*w) limit ≤ lam*w := by unfold cap; split <;> grind
  have notFull : μ*w ≤ limit := by unfold cap at gap; split at gap <;> split at gap <;> grind
  have p : 0 < w := by
    by_cases z : w = 0
    · rw [z,Rat.mul_zero,Rat.mul_zero] at gap
      grind
    grind
  rw [show cap (μ*w) limit = μ*w from if_pos notFull] at gap
  obtain ⟨k,mk,lo,high⟩ := intermediate_tick step (Rat.mul_nonneg nonnegative pos) gap (Rat.le_trans hi cover)
  have eq : ((k : Rat) * η / w)*w = (k : Rat) * η := Rat.div_mul_cancel (Rat.ne_of_gt p)
  refine ⟨p,k,mk,?_,?_⟩
  · apply Rat.not_le.mp
    intro no
    have almost := Rat.mul_le_mul_of_nonneg_right no pos
    rw [eq] at almost
    grind
  · apply Rat.not_le.mp
    intro no
    have almost := Rat.mul_le_mul_of_nonneg_right no pos
    rw [eq] at almost
    grind

def breaks (I : Instance V) (η : Rat) (m : Nat) : List Rat :=
  I.vertices.flatMap fun v =>
    if 0 < I.w v then (List.range (m+1)).map (fun k : Nat => ((k : Rat) * η) / I.w v)
    else []

omit [DecidableEq V] in
theorem breaks_count (I : Instance V) (η : Rat) (m : Nat) :
    (breaks I η m).length ≤ I.vertices.length * (m+1) := by
  unfold breaks
  generalize I.vertices = vs
  induction vs with
  | nil => simp
  | cons z vs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
    split <;> simp only [List.length_map,List.length_range,List.length_nil] <;> omega

end Orienteering.Growth
