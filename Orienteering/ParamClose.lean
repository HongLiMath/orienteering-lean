import Orienteering.ParamDischarge

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {b c : State V} {e d : Rat}


theorem Close.weaken (h : Close I s q e) (le : e ≤ d) : Close I s q d :=
  ⟨Rat.le_trans h.pos le,h.order,fun v => by have := h.clock v; grind,
    fun r m fin => by have := h.funds _ m fin; grind⟩

theorem Close.small (h : Close I s q e) (a : Sound I A s) (clean : Clear I q)
    (act : Action I s b) : Close I b q (2*e) := by
  have bound : e ≤ 2*e := by have := h.pos; grind
  apply Close.weaken _ bound
  have order := h.order.small_action a clean act
  cases act with
  | retire => exact ⟨h.pos,order,h.clock,h.funds⟩
  | @merge x y ne tight =>
    have eq : q.rep x = q.rep y := order.refines ((joined ..).mpr (.inr (.inl ⟨rfl,rfl⟩)))
    refine ⟨h.pos,order,h.clock,?_⟩
    intro r m fin
    rw [move_cash _ a ne,group_sub,group_add,group_delta,group_delta,h.order.rep a x,
      h.order.rep a y,eq]
    have := h.funds _ m fin
    grind

theorem Close.large (h : Close I s q e) (a : Sound I A q)
    (act : Action I q c) : Close I s c (2*e) := by
  have le : e ≤ 2*e := by have := h.pos; grind
  have order := h.order.large_action a act
  cases act with
  | retire => exact ⟨(h.weaken le).pos,order,(h.weaken le).clock,(h.weaken le).funds⟩
  | @merge x y ne tight =>
    refine ⟨Rat.le_trans h.pos le,order,(h.weaken le).clock,?_⟩
    intro r m fin
    simp [State.merge] at m fin
    rw [group_merge _ _ _ _ m.2]
    simp only [State.merge,column_eq]
    split
    · next eq =>
      rw [if_pos eq] at fin
      have := h.funds _ (a.listed x) fin.1
      have := h.funds _ (a.listed y) fin.2
      grind
    · next diff =>
      rw [if_neg diff] at fin
      exact (h.weaken le).funds _ m.1 fin

def factor (I : Instance V) : Rat := 3 + 2*(I.vertices.length : Rat)

omit [DecidableEq V] in
theorem factor_pos (I : Instance V) : 0 ≤ factor I := by
  have := Rat.natCast_nonneg (a := I.vertices.length)
  unfold factor
  grind

omit [DecidableEq V] in
theorem factor_cost (I : Instance V) (p : 0 ≤ e) :
    e+(e+e) ≤ factor I * e ∧ e+(I.vertices.length : Rat)*(e+e) ≤ factor I * e := by
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := I.vertices.length)) p
  unfold factor
  rw [Rat.add_mul,Rat.mul_assoc,Rat.mul_add (I.vertices.length : Rat)]
  grind

theorem charge_short (a : Sound I A s) (w : Weights g) (pos : 0 ≤ d)
    (short : d ≤ e+e) :
    0 ≤ period s d g ∧ period s d g ≤ (I.vertices.length : Rat)*(e+e) := by
  have le := nodup_length a.nodup (ys := I.vertices) (fun v _ => I.complete v)
  have b := rate_bounds s w
  have top := Rat.le_trans b.2 (Rat.natCast_le_natCast.mpr le)
  rw [rate_scale]
  exact ⟨Rat.mul_nonneg pos b.1,by
    rw [Rat.mul_comm]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right top pos)
      (Rat.mul_le_mul_of_nonneg_left short Rat.natCast_nonneg)⟩

/-- A short segment may be charged in full. On a longer segment all
active blocks coincide and their contributions cancel. -/
theorem Close.during (h : Close I s q e) (locked : Locked I q) (w : Weights g)
    (small : Span I A s d) (big : Span I A q d) :
    Close I (s.advance I d) (q.advance I d) (factor I*e) ∧
    period s d g ≤ period q d g + factor I*e ∧ period q d g ≤ period s d g + factor I*e := by
  have ord := h.order.during small big (fun _ k => k)
  have nonneg := h.pos
  have edge := factor_cost I h.pos
  have enough : 0 ≤ factor I*e := by grind
  have pos := small.nonneg
  by_cases long : e+e < d
  · have same := h.agree locked small big long
    have eq : period s d g = period q d g := by
      rw [rate_scale,rate_scale,same.rate small.initial big.initial]
    refine ⟨⟨enough,ord,?_,?_⟩,by grind,by grind⟩
    · intro v
      have c := h.clock v
      rw [age_at,age_at]
      have rise : q.increase d v = s.increase d v := by simp only [State.increase,same.live v]
      rw [rise]
      grind
    · intro r m fin
      change q.fixed r = false at fin
      change (q.advance I d).cash r ≤ groupSum I q r _ + _
      have payment := same.debit I big.initial pos r m
      have balance := h.funds r m fin
      rw [cash_at]
      by_cases v : r ∈ q.live <;> simp only [v,fin,true_and,false_and,if_true,if_false] at payment ⊢ <;> grind
  · have short := Rat.not_lt.mp long
    have f := charge_short small.initial w pos short
    have j := charge_short big.initial w pos short
    refine ⟨⟨enough,ord,?_,?_⟩,by grind,by grind⟩
    · intro v
      have := h.clock v
      rw [age_at,age_at,State.increase,State.increase]
      split <;> split <;> grind
    · intro r m fin
      change q.fixed r = false at fin
      change (q.advance I d).cash r ≤ groupSum I q r _ + _
      have payment := Rat.le_trans (debit_all I s q r pos)
        (Rat.mul_le_mul_of_nonneg_left short Rat.natCast_nonneg)
      have balance := h.funds r m fin
      rw [cash_at]
      split <;> grind

end Orienteering.Growth.Param
