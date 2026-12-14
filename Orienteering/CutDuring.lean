import Orienteering.CutLocal

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

variable (h : Local I S s q) (cs : Closed S s) (cq : Closed S q)


include h cq in
theorem Local.activity (a : Sound I A s) (b : Sound I A q)
    (clean : Clear I s) (hz : S z) (live : s.active z) : q.active z := by
  by_cases yes : q.active z
  · exact yes
  have cold := b.spent z yes
  have fin : q.fixed (q.rep z) = false := by have := b.permanent z; grind
  have f : s.fixed (s.rep z) = false := by have := h.fixed a b hz; grind
  have pos := clean.funds z live f
  have le := h.row cq a b hz fin
  grind

include h cq in
theorem Local.decrease (a : Sound I A s) (big : Sound I A q)
    (pos : 0 ≤ t) (r : V) (hr : S r) (fin : q.fixed r = false)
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
    have fixed := h.fixed a big ((cq.root big z).mp (eq.symm ▸ hr))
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

include h cq in
theorem Local.after_balance (small : Span I A s t)
    (large : Span I A q t)
    (r : V) (m : r ∈ q.roots) (hr : S r) (fin : q.fixed r = false) :
    groupSum I q r (reserveAt (s.advance I t)) ≤ (q.advance I t).cash r := by
  have a := small.initial
  have b := large.initial
  have low : 0 ≤ (q.advance I t).cash r := by
    have le := large.last.balance r
    change 0 ≤ (q.advance I t).cash (q.rep r) at le
    rwa [b.root r m] at le
  by_cases some : ∃ z, q.rep z = r ∧ reserveAt s z ≠ 0
  · obtain ⟨z,eq,nz⟩ := some
    have decay := h.decrease cq a b small.nonneg r hr fin z eq nz
    have before := h.cash r m hr fin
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

include h cq in
theorem Local.during
    (small : Span I A s t) (large : Span I A q t)
    :
    Local I S (s.advance I t) (q.advance I t) := by
  refine ⟨h.refines,?_,h.after_balance cq small large⟩
  intro z hz
  rw [age_at,age_at]
  have pos := small.nonneg
  have age := h.age z hz
  by_cases nonzero : 0 < t
  · have act := h.activity cq small.initial large.initial (small.clean nonzero) hz
    unfold State.increase
    split <;> split <;> grind
  unfold State.increase
  split <;> split <;> grind

end Orienteering.Growth.Cuts
