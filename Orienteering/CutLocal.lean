import Orienteering.CutWeights

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

/-- A union of current blocks. All earlier partitions also respect it. -/
def Closed (S : V → Prop) (s : State V) :=
  ∀ ⦃x y⦄, s.rep x = s.rep y → S x → S y

theorem forward (h : Action I s q) (eq : s.rep x = s.rep y) : q.rep x = q.rep y := by
  cases h with
  | retire => exact eq
  | merge => exact (joined ..).mpr (.inl eq)

theorem keep (h : Course I A n s t b) (eq : s.rep x = s.rep y) : b.rep x = b.rep y := by
  induction h with
  | finish => exact eq
  | more _ _ move _ ih => exact ih (forward move eq)

theorem earlier (h : Course I A n s t b) (u : Closed S b) : Closed S s :=
  fun _ _ e => u (keep h e)

omit [DecidableEq V] in
theorem Closed.root (h : Closed S s) (a : Sound I A s) (x : V) : S (s.rep x) ↔ S x :=
  ⟨h (a.root _ (a.listed x)),h (a.root _ (a.listed x)).symm⟩

/-- The order relation restricted to blocks in S. Both schedules
are required to respect S up to the common observation time. -/
structure Local (I : Instance V) (S : V → Prop) (s q : State V) : Prop where
  refines : ∀ ⦃x y⦄, S x → s.rep x = s.rep y → q.rep x = q.rep y
  age : ∀ z, S z → s.age z ≤ q.age z
  cash : ∀ r ∈ q.roots, S r → q.fixed r = false → groupSum I q r (reserveAt s) ≤ q.cash r

variable (h : Local I S s q) (cs : Closed S s) (cq : Closed S q)

include h in
theorem Local.fixed (a : Sound I A s) (b : Sound I A q)
    (hz : S z) (p : s.fixed (s.rep z) = true) :
    q.fixed (q.rep z) = true := by
  obtain ⟨v,pv,e⟩ := (a.marked z).mp p
  exact (b.marked z).mpr ⟨v,pv,(h.refines hz e.symm).symm⟩

include h in
theorem Local.rep (a : Sound I A s) (hz : S z) : q.rep (s.rep z) = q.rep z :=
  (h.refines hz (a.root _ (a.listed z)).symm).symm

include h cq in
theorem Local.row (a : Sound I A s) (b : Sound I A q) (hz : S z)
    (fin : q.fixed (q.rep z) = false) : s.cash (s.rep z) ≤ q.cash (q.rep z) := by
  have le := h.cash _ (b.listed z) ((cq.root b z).mpr hz) fin
  let f := fun v => if q.rep v = q.rep z then reserveAt s v else 0
  have pos : ∀ v ∈ I.vertices, 0 ≤ f v := by
    intro v _
    unfold f
    split
    · exact balance_nonneg a _
    exact Rat.le_refl
  have lt := one_le _ pos (I.complete (s.rep z))
  have e : f (s.rep z) = s.cash (s.rep z) := by
    rw [show f (s.rep z) = reserveAt s (s.rep z) from if_pos (h.rep a hz)]
    exact if_pos (a.root _ (a.listed z))
  rw [e] at lt
  exact Rat.le_trans lt le

end Orienteering.Growth.Cuts
