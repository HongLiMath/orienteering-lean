import Orienteering.GrowthProbe
import Orienteering.GrowthSum

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {q b c : State V} {B : V → Bool} {u v μ : Rat}


/-- Store the balance exactly once, at its representative. This lets us
compare partitions by summing over the original vertex enumeration. -/
def reserveAt (s : State V) (z : V) := if s.rep z = z then s.cash z else 0

structure Dominates (I : Instance V) (s q : State V) : Prop where
  refines : ∀ ⦃x y⦄, s.rep x = s.rep y → q.rep x = q.rep y
  age : ∀ z, s.age z ≤ q.age z
  cash : ∀ r ∈ q.roots, q.fixed r = false → groupSum I q r (reserveAt s) ≤ q.cash r

theorem start_order (I : Instance V) (A B : V → Bool) (le : μ ≤ lam) :
    Dominates I (start I A μ) (start I B lam) := by
  refine ⟨fun _ _ e => e,fun _ => Rat.le_refl,?_⟩
  intro r m _
  simp only [groupSum,reserveAt,start,id_eq,column_eq,if_true]
  rw [single_sum I.once,if_pos (I.complete r)]
  exact Rat.mul_le_mul_of_nonneg_right le (I.positive r)

theorem Dominates.fixed (h : Dominates I s q) (a : Sound I A s) (b : Sound I B q)
    (ab : ∀ z, A z = true → B z = true) (z : V) (p : s.fixed (s.rep z) = true) :
    q.fixed (q.rep z) = true := by
  obtain ⟨v,pv,e⟩ := (a.marked z).mp p
  exact (b.marked z).mpr ⟨v,ab _ pv,h.refines e⟩

theorem balance_nonneg (a : Sound I A s) (z : V) : 0 ≤ reserveAt s z := by
  unfold reserveAt
  split
  · next e => simpa only [e] using a.balance z
  exact Rat.le_refl

theorem Dominates.rep (h : Dominates I s q) (a : Sound I A s) (x : V) :
    q.rep (s.rep x) = q.rep x := h.refines (a.root _ (a.listed x))

theorem Dominates.row (h : Dominates I s q) (a : Sound I A s) (b : Sound I B q) (z : V)
    (fin : q.fixed (q.rep z) = false) : s.cash (s.rep z) ≤ q.cash (q.rep z) := by
  have le := h.cash _ (b.listed z) fin
  let f := fun v => if q.rep v = q.rep z then reserveAt s v else 0
  have pos : ∀ v ∈ I.vertices, 0 ≤ f v := by
    intro v _
    unfold f
    split
    · exact balance_nonneg a _
    exact Rat.le_refl
  have lt := one_le _ pos (I.complete (s.rep z))
  have e : f (s.rep z) = s.cash (s.rep z) := by
    rw [show f (s.rep z) = reserveAt s (s.rep z) from if_pos (h.rep a z)]
    exact if_pos (a.root _ (a.listed z))
  rw [e] at lt
  exact Rat.le_trans lt le

theorem Dominates.activity (h : Dominates I s q) (a : Sound I A s) (b : Sound I B q)
    (ab : ∀ z, A z = true → B z = true) (clean : Clear I s) (z : V) (live : s.active z) :
    q.active z := by
  by_cases yes : q.active z
  · exact yes
  have cold := b.spent z yes
  have fin : q.fixed (q.rep z) = false := by have := b.permanent z; grind
  have f : s.fixed (s.rep z) = false := by have := h.fixed a b ab z; grind
  have pos := clean.funds z live f
  have le := h.row a b z fin
  grind

theorem group_add (I : Instance V) (s : State V) (r : V) (f g : V → Rat) :
    groupSum I s r (fun z => f z + g z) = groupSum I s r f + groupSum I s r g := by
  unfold groupSum
  rw [← Prune.Path.add_sum]
  apply congr_total
  intro z _
  split <;> grind

theorem group_delta (I : Instance V) (q : State V) (r x : V) (t : Rat) :
    groupSum I q r (fun z => if z = x then t else 0) =
      if q.rep x = r then t else 0 := by
  have eq := single_sum I.once x (fun z => if q.rep z = r then t else 0)
  rw [if_pos (I.complete x)] at eq
  refine Eq.trans (congr_total _ ?_) eq
  intro z _
  dsimp only
  split <;> split <;> grind

theorem move_cash (I : Instance V) (a : Sound I A s) (ne : s.rep x ≠ s.rep y) :
    reserveAt (s.merge I x y) =
      fun z => (reserveAt s z + (if z = s.rep x then s.cash (s.rep y) else 0)) -
        (if z = s.rep y then s.cash (s.rep y) else 0) := by
  funext z
  have rx := a.root _ (a.listed x)
  have ry := a.root _ (a.listed y)
  simp only [reserveAt,State.merge,column_eq]
  by_cases u : z = s.rep x
  · subst z; simp [rx,ne]; grind
  by_cases v : z = s.rep y
  · subst z; simp [ry,ne,ne.symm]; grind
  simp only [if_neg u,if_neg v,Rat.add_zero]
  split <;> (try split) <;> grind

theorem Dominates.small_action (h : Dominates I s q) (a : Sound I A s) (clean : Clear I q)
    (act : Action I s b) : Dominates I b q := by
  cases act with
  | retire => exact ⟨h.refines,h.age,h.cash⟩
  | @merge x y ne tight =>
    have eq : q.rep x = q.rep y := by
      by_cases e : q.rep x = q.rep y
      · exact e
      have := clean.edges x y e
      have := h.age x
      have := h.age y
      grind
    refine ⟨?_,h.age,?_⟩
    · intro u v e
      rcases (joined ..).mp e with uv | ⟨ux,vy⟩ | ⟨uy,vx⟩
      · exact h.refines uv
      · exact (h.refines ux).trans (eq.trans (h.refines vy).symm)
      exact (h.refines uy).trans (eq.symm.trans (h.refines vx).symm)
    · intro r m fin
      rw [move_cash _ a ne,group_sub,group_add,group_delta,group_delta,h.rep a x,h.rep a y,eq]
      have := h.cash _ m fin
      grind

theorem Dominates.large_action (h : Dominates I s q) (b : Sound I B q)
    (act : Action I q c) : Dominates I s c := by
  cases act with
  | retire => exact ⟨h.refines,h.age,h.cash⟩
  | @merge x y ne tight =>
    refine ⟨fun _ _ e => (joined ..).mpr (.inl (h.refines e)),h.age,?_⟩
    intro r m fin
    simp [State.merge] at m fin
    rw [group_merge _ _ _ _ m.2]
    simp only [State.merge,column_eq]
    split
    · next eq =>
      rw [if_pos eq] at fin
      have := h.cash _ (b.listed x) fin.1
      have := h.cash _ (b.listed y) fin.2
      grind
    · next e =>
      rw [if_neg e] at fin
      exact h.cash _ m.1 fin

end Orienteering.Growth
