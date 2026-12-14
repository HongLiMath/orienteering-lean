import Orienteering.GrowthOrder

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {q b c : State V} {B : V → Bool} {u v μ : Rat}


theorem reserve_le (I : Instance V) (s : State V) (z : V) (pos : 0 ≤ t) :
    reserveAt (s.advance I t) z ≤ reserveAt s z := by
  simp only [reserveAt,State.advance,column_eq]
  split <;> (try split) <;> grind

/-- If a finite large block contains at least one unspent small balance,
that smaller block pays the full elapsed time. Any other small blocks in
the large block can only decrease their balances. -/
theorem Dominates.decrease (h : Dominates I s q) (a : Sound I A s) (big : Sound I B q)
    (ab : ∀ z, A z = true → B z = true) (pos : 0 ≤ t) (r : V) (fin : q.fixed r = false)
    (z : V) (eq : q.rep z = r) (nz : reserveAt s z ≠ 0) :
    t ≤ groupSum I q r (reserveAt s) - groupSum I q r (reserveAt (s.advance I t)) := by
  have root : s.rep z = z := by unfold reserveAt at nz; split at nz <;> grind
  have live : s.active z := by
    by_cases active : s.active z
    · exact active
    have zero := a.spent z active
    rw [root] at zero
    exact (nz (by simp [reserveAt,root,zero])).elim
  have finite : s.fixed z = false := by
    have fixed := h.fixed a big ab z
    rw [eq,fin,root] at fixed
    grind
  have mem : z ∈ s.live := by simpa only [State.active,root] using live
  have charged : reserveAt (s.advance I t) z = reserveAt s z - t := by
    simp [reserveAt,State.advance,root,finite,mem]
  rw [← group_sub]
  let paid := fun w => if q.rep w = r then reserveAt s w - reserveAt (s.advance I t) w else 0
  have all : ∀ w ∈ I.vertices, 0 ≤ paid w := by
    intro w _
    have := reserve_le I s w pos
    unfold paid
    split <;> grind
  have row : paid z = t := by simp only [paid,if_pos eq,charged]; grind
  have le := one_le I.vertices all (I.complete z)
  rw [row] at le
  exact le

theorem Dominates.after_balance (h : Dominates I s q) (small : Span I A s t)
    (large : Span I B q t) (ab : ∀ z, A z = true → B z = true)
    (r : V) (m : r ∈ q.roots) (fin : q.fixed r = false) :
    groupSum I q r (reserveAt (s.advance I t)) ≤ (q.advance I t).cash r := by
  have a := small.initial
  have b := large.initial
  have low : 0 ≤ (q.advance I t).cash r := by
    have le := large.last.balance r
    change 0 ≤ (q.advance I t).cash (q.rep r) at le
    rwa [b.root r m] at le
  by_cases some : ∃ z, q.rep z = r ∧ reserveAt s z ≠ 0
  · obtain ⟨z,eq,nz⟩ := some
    have decay := h.decrease a b ab small.nonneg r fin z eq nz
    have before := h.cash r m fin
    have pos := small.nonneg
    rw [cash_at]
    split <;> grind
  have empty : groupSum I q r (reserveAt (s.advance I t)) = 0 := by
    refine Eq.trans (congr_total I.vertices ?_) (sum_zero _)
    intro z _
    split
    · next e =>
      have none : reserveAt s z = 0 :=
        Classical.byContradiction (fun nz => some ⟨z,e,nz⟩)
      have := reserve_le I s z small.nonneg
      have := balance_nonneg small.last z
      grind
    rfl
  rw [empty]
  exact low

theorem Dominates.during (h : Dominates I s q)
    (small : Span I A s t) (large : Span I B q t)
    (ab : ∀ z, A z = true → B z = true) :
    Dominates I (s.advance I t) (q.advance I t) := by
  refine ⟨h.refines,?_,h.after_balance small large ab⟩
  intro z
  rw [age_at,age_at]
  have pos := small.nonneg
  have age := h.age z
  by_cases nonzero : 0 < t
  · have act := h.activity small.initial large.initial ab (small.clean nonzero) z
    unfold State.increase
    split <;> split <;> grind
  unfold State.increase
  split <;> split <;> grind

end Orienteering.Growth
