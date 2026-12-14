import Orienteering.GrowthChoice

namespace Orienteering.Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

/-- One representative per block. Finite balances vanish on inactive blocks.
The load test only needs to be stored for edges between distinct blocks. -/
structure Sound (I : Instance V) (A : V → Bool) (s : State V) : Prop where
  nodup : s.roots.Nodup
  listed : ∀ x, s.rep x ∈ s.roots
  root : ∀ r ∈ s.roots, s.rep r = r
  marked : ∀ x, s.fixed (s.rep x) = true ↔ ∃ v, A v = true ∧ s.rep v = s.rep x
  permanent : ∀ x, s.fixed (s.rep x) = true → s.active x
  balance : ∀ x, 0 ≤ s.cash (s.rep x)
  spent : ∀ x, ¬ s.active x → s.cash (s.rep x) = 0
  elapsed : ∀ x, 0 ≤ s.age x
  feasible : ∀ x y, s.rep x ≠ s.rep y → s.age x + s.age y ≤ I.d x y

theorem initial (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) :
    Sound I A (start I A lam) := by
  refine ⟨I.once,I.complete,fun _ _ => rfl,?_,fun x _ => I.complete x,?_,?_,fun _ => Rat.le_refl,?_⟩
  · simp [start]
  · intro x
    simpa [start] using Rat.mul_nonneg pos (I.positive x)
  · exact fun x h => (h (I.complete x)).elim
  · intro x y _
    simpa [start,Rat.zero_add] using I.nonneg x y

theorem half (a : Rat) : a / 2 + a / 2 = a := by grind

theorem edge_time (h : link I s x y = some (t,.join x y)) :
    s.rep x ≠ s.rep y ∧
    s.increase t x + s.increase t y = s.gap I x y ∧
    (s.active x ∨ s.active y ∨ t = 0) := by
  have := half (s.gap I x y)
  simp only [link] at h
  unfold State.increase
  split at h <;> (try split at h) <;> (try split at h) <;> grind

theorem delay (a : Sound I A s) (h : next I s = some o) : 0 ≤ o.1 := by
  obtain ⟨t,e⟩ := o
  cases e with
  | join x y =>
    obtain ⟨sep,eq,moving⟩ := edge_time (chosen_link h)
    have := a.feasible x y sep
    simp only [State.increase,State.gap] at eq
    change 0 ≤ t
    grind
  | deactivate x =>
    rw [← (chosen_expiry h).2.2]
    exact a.balance x

theorem affordable (h : next I s = some o)
    (live : s.active x) (finite : s.fixed (s.rep x) = false) :
    o.1 ≤ s.cash (s.rep x) := by
  have hx : expiry s x = some (s.cash (s.rep x),.deactivate x) :=
    if_pos ⟨live,finite⟩
  exact (chosen h).2.2 _ (expiry_in hx)

theorem admissible (a : Sound I A s) (h : next I s = some o)
    (sep : s.rep x ≠ s.rep y) :
    s.increase o.1 x + s.increase o.1 y ≤ s.gap I x y := by
  have old := a.feasible x y sep
  have g : 0 ≤ s.gap I x y := by unfold State.gap; grind
  by_cases both : s.active x ∧ s.active y
  · have m : link I s x y = some (s.gap I x y / 2,.join x y) := by
      simp [link,sep,both]
    have le : o.1 ≤ s.gap I x y / 2 := (chosen h).2.2 _ (link_in m)
    have := half (s.gap I x y)
    simp only [State.increase,if_pos both.1,if_pos both.2]
    grind
  by_cases one : s.active x ∨ s.active y
  · have m : link I s x y = some (s.gap I x y,.join x y) := by
      simp only [link,if_neg sep,if_neg both]
      exact if_pos (by grind)
    have le : o.1 ≤ s.gap I x y := (chosen h).2.2 _ (link_in m)
    unfold State.increase
    split <;> split <;> grind
  unfold State.increase
  split <;> split <;> grind

/-- At a deactivation every remaining edge between blocks has positive slack. -/
theorem strict_at_expiry (a : Sound I A s) {z : V}
    (h : next I s = some (t,.deactivate z)) (sep : s.rep x ≠ s.rep y) :
    s.increase t x + s.increase t y < s.gap I x y := by
  have old := a.feasible x y sep
  have g : 0 ≤ s.gap I x y := by unfold State.gap; grind
  by_cases both : s.active x ∧ s.active y
  · have m : link I s x y = some (s.gap I x y / 2,.join x y) := by
      simp [link,sep,both]
    have lt : t < s.gap I x y / 2 := priority h _ m
    have := half (s.gap I x y)
    simp only [State.increase,if_pos both.1,if_pos both.2]
    grind
  by_cases one : s.active x ∨ s.active y ∨ s.gap I x y = 0
  · have m : link I s x y = some (s.gap I x y,.join x y) := by
      simp only [link,if_neg sep,if_neg both,if_pos one]
    have lt : t < s.gap I x y := priority h _ m
    have pos : 0 ≤ t := delay a h
    unfold State.increase
    split <;> split <;> grind
  unfold State.increase
  split <;> split <;> grind

theorem Sound.advance (a : Sound I A s) (h : next I s = some o) :
    Sound I A (s.advance I o.1) := by
  have pos := delay a h
  refine ⟨a.nodup,a.listed,a.root,a.marked,a.permanent,?_,?_,?_,?_⟩
  · intro x
    have := a.balance x
    simp only [State.advance,column_eq]
    split
    · next cond =>
        have le := affordable h (x := x) cond.1 cond.2
        grind
    exact this
  · intro x no
    change ¬ s.active x at no
    have ne : s.rep x ∉ s.live := no
    simp [State.advance,ne,a.spent x no]
  · intro x
    have := a.elapsed x
    simp only [State.advance,column_eq,State.increase]
    split <;> grind
  · intro x y sep
    have le := admissible a h (x := x) (y := y) sep
    unfold State.gap at le
    simp only [State.advance,column_eq]
    grind

end Orienteering.Growth
