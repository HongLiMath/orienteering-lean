import Orienteering.Leaf
import Orienteering.Rounding

/-! How the records, margin and column bounds suffice for the quota
guarantee. No assumption about the existence of a successful table entry
is made here. -/

namespace Orienteering.DP
variable {V : Type}

structure Stage (V : Type) where
  price : Rat
  extra : Rat
  slots : List (Slot V)

/-- Continuity of the total ordinary credit across adjacent pairs.
Only the final record has to clear the quota. -/
inductive Chain (q : Rat) : Rat → List (Stage V) → Prop where
  | done {x} : q ≤ x → Chain q x []
  | step {s : Stage V} {ss} : Chain q (hi s.slots) ss → Chain q (lo s.slots) (s :: ss)

theorem crossing_stage {q x : Rat} {ss : List (Stage V)} (h : Chain q x ss) (hx : x < q) :
    ∃ s ∈ ss, lo s.slots < q ∧ q ≤ hi s.slots := by
  induction h with
  | done he => exact (Rat.not_le.mpr hx he).elim
  | @step s ss h ih =>
    by_cases high : q ≤ hi s.slots
    · exact ⟨s, .head _, hx, high⟩
    · obtain ⟨v, hm, hl, hu⟩ := ih (Rat.not_le.mp high)
      exact ⟨v, .tail _ hm, hl, hu⟩

/-- Local bounds and a global budget for a stage. The bound is on the
sum of base costs before the reward corrections. It is enough to reserve
the surcharge for a single interval. -/
structure Priced (q bound : Rat) (s : Stage V) : Prop where
  menus : ∀ i ∈ s.slots, Menu s.price s.extra i
  quota : target s.slots = q
  nonneg : 0 ≤ s.extra
  available : base s.slots + s.extra ≤ bound

theorem Priced.localBounds {q bound : Rat} {s : Stage V} (h : Priced q bound s) :
    ∀ i ∈ s.slots, Local s.price s.extra i :=
  fun i hi => (h.menus i hi).toLocal

theorem combine {q bound : Rat} (s : Stage V) (ss : List (Stage V))
    (initial : s.price = 0) (chain : Chain q (lo s.slots) (s :: ss))
    (h : ∀ v ∈ s :: ss, Priced q bound v) :
    ∃ v ∈ s :: ss, ∃ es, Selection v.slots es ∧ q ≤ score es ∧ cost es ≤ bound := by
  by_cases h0 : q ≤ lo s.slots
  · have hs := h s (.head _)
    obtain ⟨sel, val, charge⟩ := ordinary s.slots hs.localBounds Slot.before (fun _ => .inl rfl)
    change score (s.slots.map Slot.before) = lo s.slots at val
    refine ⟨s, .head _, _, sel, val.symm ▸ h0, ?_⟩
    rw [initial, Rat.zero_mul, Rat.add_zero] at charge
    have := hs.available
    have := hs.nonneg
    grind
  · obtain ⟨v, hv, lo', hi'⟩ := crossing_stage chain (Rat.not_le.mp h0)
    have hs := h v hv
    obtain ⟨es, sel, hw, hc⟩ := one_adjustment v.slots hs.localBounds lo' hi'
    rw [hs.quota] at hc
    have zero : q - q = 0 := by grind
    rw [zero, Rat.mul_zero, Rat.add_zero] at hc
    exact ⟨v, hv, es, sel, hw, Rat.le_trans hc hs.available⟩

/-- A selected sequence must be composable in the graph. This property
does not impose any quota or approximation factor on the sequence. -/
def Embeds (g : Graph V) (n : Nat) (s : Stage V) : Prop :=
  ∀ es, Selection s.slots es →
    ∃ p, Run g g.edges p ∧ p.node = g.sink ∧ p.steps ≤ 2 * n ∧
      score es ≤ p.credit ∧ p.cost ≤ cost es

/-- The scale equation avoids division, including the zero scale.
The comparison excess is denoted by x and the largest step cost by h. -/
structure Scale (g : Graph V) (n : Nat) (x h : Rat) : Prop where
  unit_eq : 128 * (n : Rat) * g.unit = h
  columns : g.unit = 0 ∨ g.cap = 256 * n * n
  upper : x ≤ (n : Rat) * h

theorem Scale.fits {g : Graph V} {n : Nat} {x h : Rat} (hs : Scale g n x h) :
    2 * x ≤ (g.cap : Rat) * g.unit := by
  have heq : (g.cap : Rat) * g.unit = 2 * ((n : Rat) * h) := by
    rw [← hs.unit_eq]
    rcases hs.columns with h0 | hcap
    · rw [h0]; grind
    · rw [hcap, Rat.natCast_mul, Rat.natCast_mul]
      grind
  rw [heq]
  have := hs.upper
  grind

/-- R is in the original units. In the nonmonotone case the reserve
is R/4 plus connector savings. The factor 4 is cleared throughout. -/
def Margin (h bound x : Rat) : Prop :=
  ∃ R conn : Rat, 0 < R ∧ 0 ≤ conn ∧
    4 * (bound + conn) + R ≤ 8 * x ∧ (h ≤ conn ∨ h ≤ 13 * R)

theorem margin_pays {g : Graph V} {n steps : Nat} {x h bound : Rat}
    (hμ : 0 ≤ g.unit) (hs : Scale g n x h) (hm : Margin h bound x)
    (ht : steps ≤ 2 * n) :
    bound + (steps : Rat) * g.unit ≤ 2 * x := by
  obtain ⟨R, conn, hr, hc, hsum, hcmax⟩ := hm
  have hle := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ht) hμ
  rw [Rat.natCast_mul] at hle
  have hunit := hs.unit_eq
  have eq : 64 * (((2 : Nat) : Rat) * (n : Rat) * g.unit) = h := by grind
  grind


end Orienteering.DP
