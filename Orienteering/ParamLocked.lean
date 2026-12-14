import Orienteering.ParamPrices

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {b c : State V} {e d : Rat}


/-- A block is connected by edges whose lengths do not exceed the sum
of the two current active times. Once an edge has joined its ends,
subsequent growth can only increase that sum. -/
def Locked (I : Instance V) (s : State V) :=
  ∀ D : Region V,
    (∀ i j, s.rep i = s.rep j → I.d i j ≤ s.age i + s.age j → D i → D j) →
    ∀ i j, s.rep i = s.rep j → D i → D j

theorem locked_start (I : Instance V) (A : V → Bool) (t : Rat) : Locked I (start I A t) := by
  intro D _ i j eq hi
  change i = j at eq
  exact eq ▸ hi

theorem Locked.advance (a : Locked I s) (pos : 0 ≤ t) : Locked I (s.advance I t) := by
  intro D closed i j eq di
  apply a D _ i j eq di
  intro u v same le
  refine closed u v same ?_
  rw [age_at,age_at,State.increase,State.increase]
  split <;> split <;> grind

theorem Locked.action (a : Locked I s) (act : Action I s q) : Locked I q := by
  cases act with
  | retire => exact a
  | @merge x y ne tight =>
    intro D closed
    have prior : ∀ i j, s.rep i = s.rep j → D i → D j :=
      a D (fun i j eq le => closed i j ((joined ..).mpr (.inl eq)) le)
    have xy : (s.merge I x y).rep x = (s.merge I x y).rep y :=
      (joined ..).mpr (.inr (.inl ⟨rfl,rfl⟩))
    have fwd := closed x y xy (by change I.d x y ≤ s.age x + s.age y; grind)
    have back := closed y x xy.symm (by
      change I.d y x ≤ s.age y + s.age x
      rw [I.symm y x]; grind)
    intro i j eq h
    rcases (joined ..).mp eq with ij | ⟨ix,jy⟩ | ⟨iy,jx⟩
    · exact prior i j ij h
    · exact prior y j jy.symm (fwd (prior i x ix h))
    exact prior x j jx.symm (back (prior i y iy h))

structure Close (I : Instance V) (s q : State V) (e : Rat) : Prop where
  pos : 0 ≤ e
  order : Dominates I s q
  clock : ∀ v, q.age v ≤ s.age v + e
  funds : ∀ r ∈ q.roots, q.fixed r = false →
    q.cash r ≤ groupSum I q r (reserveAt s) + e

structure ActiveMatch (s q : State V) : Prop where
  live : ∀ v, s.active v ↔ q.active v
  cell : ∀ v, s.active v → s.cell v = q.cell v

/-- If a small active block is split from other parts of its large block,
an edge out of it must go tight within twice the clock error. -/
theorem Close.active_cell (h : Close I s q e) (locked : Locked I q)
    (small : Span I A s d) (long : e+e < d) (v : V) (live : s.active v) :
    s.cell v = q.cell v := by
  funext j
  apply propext
  refine ⟨fun sj => h.order.refines sj,?_⟩
  intro eq
  refine locked (s.cell v) ?_ v j (Eq.symm eq) rfl
  intro a b _ paid member
  by_cases same : s.rep a = s.rep b
  · exact same.symm.trans member
  have active : s.active a := by
    change s.rep a = s.rep v at member
    unfold State.active at live ⊢
    rw [member]; exact live
  have le := small.last.feasible a b same
  have := h.clock a
  have := h.clock b
  have := small.nonneg
  rw [age_at,age_at,State.increase,if_pos active,State.increase] at le
  split at le <;> grind

theorem Close.has_live (h : Close I s q e) (small : Sound I A s)
    (big : Span I A q d) (long : e+e < d) (v : V) (live : q.active v) :
    ∃ z, q.rep z = q.rep v ∧ s.active z := by
  have a := big.initial
  cases fixed : q.fixed (q.rep v) with
  | true =>
    obtain ⟨z,az,eq⟩ := (a.marked v).mp fixed
    exact ⟨z,eq,always_active small az⟩
  | false =>
    apply Classical.byContradiction
    intro no
    have z : groupSum I q (q.rep v) (reserveAt s) = 0 := by
      refine Eq.trans (congr_total I.vertices ?_) (sum_zero _)
      intro u _
      split
      · next eq =>
        have idle : ¬s.active u := fun hu => no ⟨u,eq,hu⟩
        have empty := small.spent u idle
        unfold reserveAt
        split <;> grind
      rfl
    have b := h.funds _ (a.listed v) fixed
    rw [z] at b
    have c : 0 ≤ (q.advance I d).cash (q.rep v) := big.last.balance v
    rw [cash_at,if_pos ⟨live,fixed⟩] at c
    have := h.pos
    grind

theorem Close.agree (h : Close I s q e) (lock : Locked I q)
    (small : Span I A s d) (big : Span I A q d) (long : e+e < d) :
    ActiveMatch s q := by
  have cells := h.active_cell lock small long
  have ep := h.pos
  have clear := small.clean (by grind)
  refine ⟨fun v => ⟨h.order.activity small.initial big.initial (fun _ k => k) clear v,?_⟩,cells⟩
  intro live
  obtain ⟨z,eq,active⟩ := h.has_live small.initial big long v live
  have same : s.cell z v := by rw [cells z active]; exact eq.symm
  change s.rep v = s.rep z at same
  unfold State.active
  rw [same]
  exact active

end Orienteering.Growth.Param
