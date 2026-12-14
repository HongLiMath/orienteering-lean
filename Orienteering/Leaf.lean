import Orienteering.Switch

/-! The part of the interpolation argument after the degree and price
inequalities have been established. No existence of a pruning sequence,
flow solution or laminar family is assumed globally. -/
namespace Orienteering.DP

variable {V : Type}

/-- A finite sequence of changes in reward in a fixed menu. A step may
also decrease the reward. An increasing step stores the walk BEFORE
deletion, but bounds its cost at the credit AFTER deletion. -/
inductive Bridge (s : Slot V) (c δ : Rat) : Rat → Rat → Prop where
  | stop (x) : Bridge s c δ x x
  | decrease {x y z} : y ≤ x → Bridge s c δ y z → Bridge s c δ x z
  | jump {x y z} (e : Arc V) :
      e ∈ s.menu → y ≤ e.credit →
      e.cost ≤ s.base + c * (x - s.target) + δ →
      Bridge s c δ y z → Bridge s c δ x z

theorem Bridge.cross {s : Slot V} {c δ x y q : Rat}
    (h : Bridge s c δ x y) (hc : 0 ≤ c) (hl : x < q) (hu : q ≤ y) :
    ∃ e ∈ s.menu, q ≤ e.credit ∧ e.cost ≤ s.base + c * (q - s.target) + δ := by
  induction h with
  | stop => grind
  | decrease hy _ ih => exact ih (by grind) hu
  | @jump x y z e hm he hb _ ih =>
    by_cases hh : q ≤ y
    · have hdiff : x - s.target ≤ q - s.target := by grind
      have := Rat.mul_le_mul_of_nonneg_left hdiff hc
      exact ⟨e, hm, Rat.le_trans hh he, by grind⟩
    · exact ih (Rat.not_le.mp hh) hu

/-- An alternative finite sufficient condition for Local.interpolate. -/
structure Menu (c δ : Rat) (s : Slot V) : Prop where
  left : s.before ∈ s.menu
  right : s.after ∈ s.menu
  low : s.before.cost ≤ s.base + c * (s.before.credit - s.target)
  high : s.after.cost ≤ s.base + c * (s.after.credit - s.target)
  nonneg : 0 ≤ c
  bridge : Bridge s c δ s.before.credit s.after.credit

theorem Menu.toLocal {s : Slot V} {c δ : Rat} (h : Menu c δ s) : Local c δ s :=
  ⟨h.left, h.right, h.low, h.high, fun _ => h.bridge.cross h.nonneg⟩

/-- Appendix C. Cancel the price of the chain through the next leaf.
The two error terms include the payment and degree tolerances.
The reward x is the lower credit at the jump, not the actual reward
of the tree which the walk keeps. -/
theorem forest_at_lower_credit
    {F Y Yx chain discount groups t payErr degErr L C U Ω lam x k ξ E : Rat}
    (degree : F ≤ 2 * Y - 2 * chain - discount + groups + 6 * t + degErr)
    (pay : Y - Yx ≤ lam * (x - k) + chain + payErr)
    (identity : L = 2 * Yx - 2 * C - U + Ω)
    (truncation : C ≤ t + 3 * ξ) (time : 0 ≤ t)
    (tolerance : 2 * payErr + degErr + 6 * ξ ≤ E) :
    F ≤ L + 2 * lam * (x - k) - Ω - discount + groups + U + 12 * t + E := by
  rw [Rat.mul_assoc 2 lam]
  grind

/-- Equations (8), (15), (16) and (17). Costs are regrets, so the
projection gain is subtracted once more after using the gap bound.
The last assumption pays the residual charge from (18), including
a possible change of paths. The interior slack is used only once. -/
theorem charge_jump {s : Slot V} {e : Arc V}
    {x δ lam F L Ω discount groups U t E H gain winGain boundary change
      inside saving α : Rat}
    (forest : F ≤ L + 2 * lam * (x - s.target) - Ω - discount + groups + U + 12 * t + E)
    (gaps : e.cost ≤ 2 * F + H - 2 * gain + winGain + boundary + change)
    (reversal : winGain + saving - α ≤ 2 * discount - H + 2 * inside)
    (baseBound : 2 * (L - gain) - saving + α + 2 * groups + boundary + 2 * E ≤ s.base)
    (outside : 2 * (U - (Ω - inside)) + 24 * t + change ≤ δ) :
    e.cost ≤ s.base + (4 * lam) * (x - s.target) + δ := by
  rw [Rat.mul_assoc 2 lam] at forest
  rw [Rat.mul_assoc 4 lam]
  grind

/-- Ordinary endpoints use no interpolation charge. -/
theorem charge_ordinary {s : Slot V} {e : Arc V}
    {lam F L Ω discount groups E H gain winGain boundary inside saving α : Rat}
    (forest : F ≤ L + 2 * lam * (e.credit - s.target) - Ω - discount + groups + E)
    (gaps : e.cost ≤ 2 * F + H - 2 * gain + winGain + boundary)
    (reversal : winGain + saving - α ≤ 2 * discount - H + 2 * inside)
    (baseBound : 2 * (L - gain) - saving + α + 2 * groups + boundary + 2 * E ≤ s.base)
    (outside : inside ≤ Ω) :
    e.cost ≤ s.base + (4 * lam) * (e.credit - s.target) := by
  rw [Rat.mul_assoc 2 lam] at forest
  rw [Rat.mul_assoc 4 lam]
  grind

end Orienteering.DP
