import Orienteering.GrowthState

namespace Orienteering.Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

inductive History (I : Instance V) (A : V → Bool) (lam : Rat) :
    List (Frame V) → State V → Prop where
  | beginRun (pos : 0 ≤ lam) : History I A lam [] (start I A lam)
  | event {fs s o} : History I A lam fs s → next I s = some o →
      History I A lam (fs ++ [⟨s,o⟩]) (step I s o)

variable {fs : List (Frame V)}

theorem History.sound (h : History I A lam fs s) : Sound I A s := by
  induction h with
  | beginRun pos => exact initial _ _ pos
  | event _ ok ih => exact ih.step ok

theorem History.rank (h : History I A lam fs s) :
    fs.length + s.rank ≤ 3*I.vertices.length := by
  induction h with
  | beginRun => simp [start,State.rank]; omega
  | event prev ok ih =>
    have := rank_drop prev.sound ok
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem History.finish (h : History I A lam fs s) (n : Nat) (enough : s.rank ≤ n) :
    History I A lam (fs ++ (simulate I s n).periods) (simulate I s n).last ∧
    next I (simulate I s n).last = none := by
  induction n generalizing s fs with
  | zero =>
    simp only [simulate,List.append_nil]
    refine ⟨h,?_⟩
    cases e : next I s with
    | none => rfl
    | some p =>
      have := rank_drop h.sound e
      omega
  | succ n ih =>
    rw [simulate]
    split
    · next e => simpa using And.intro h e
    · next p e =>
        have smaller := rank_drop h.sound e
        simpa using ih (.event h e) (by omega)

theorem record (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) :
    History I A lam (run I A lam).periods (run I A lam).last ∧
    next I (run I A lam).last = none := by
  have init : History I A lam [] (start I A lam) := .beginRun pos
  have fuel : (start I A lam).rank ≤ 3 * I.vertices.length := by
    simp only [State.rank,start]
    omega
  simpa [run] using init.finish _ fuel

theorem length_bound (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) :
    (run I A lam).periods.length ≤ 3*I.vertices.length := by
  have := (record I A pos).1.rank
  omega

theorem connected (I : Instance V) (pos : 0 ≤ lam) {r : V} (fixed : A r = true) :
    ∀ v, (run I A lam).last.rep v = (run I A lam).last.rep r :=
  together (record I A pos).1.sound fixed (record I A pos).2

def time (fs : List (Frame V)) : Rat := (fs.map (fun f => f.move.1)).foldr (· + ·) 0

omit [DecidableEq V] in
theorem time_next (fs : List (Frame V)) (s : State V) (o : Offer V) :
    time (fs ++ [⟨s,o⟩]) = time fs + o.1 := by
  induction fs with
  | nil => simp [time,Rat.zero_add,Rat.add_zero]
  | cons f fs ih =>
    change f.move.1 + time (fs ++ [⟨s,o⟩]) = (f.move.1 + time fs) + o.1
    rw [ih,Rat.add_assoc]

theorem age_step (I : Instance V) (s : State V) (o : Offer V) (x : V) :
    (step I s o).age x = s.age x + s.increase o.1 x := by
  obtain ⟨t,e⟩ := o
  cases e <;> simp [step,change,State.merge,State.retire,State.advance]

omit [DecidableEq V] in
theorem always_active (a : Sound I A s) (fixed : A x = true) : s.active x :=
  a.permanent x ((a.marked x).mpr ⟨x,fixed,rfl⟩)

theorem History.clock (h : History I A lam fs s) (fixed : A x = true) :
    s.age x = time fs := by
  induction h with
  | beginRun => rfl
  | event prev ok ih =>
    rw [age_step,State.increase,if_pos (always_active prev.sound fixed),ih,time_next]

theorem History.age_le (h : History I A lam fs s) (v : V) : s.age v ≤ time fs := by
  induction h with
  | beginRun => exact Rat.le_refl
  | event prev ok ih =>
    rw [age_step,State.increase,time_next]
    have := delay prev.sound ok
    split <;> grind

theorem other (a : Sound I A s) (ok : next I s = some o) (v : V) :
    ∃ z, s.rep v ≠ s.rep z := by
  have n := (chosen ok).1
  have nd := a.nodup
  have root := a.root
  generalize s.roots = xs at n nd root
  cases xs with
  | nil => simp at n
  | cons x xs =>
    cases xs with
    | nil => simp at n
    | cons y ys =>
      have e := root x (by simp)
      have f := root y (by simp)
      have d : x ≠ y := by simp at nd; grind
      by_cases eq : s.rep v = s.rep x
      · exact ⟨y,by grind⟩
      exact ⟨x,eq⟩

/-- No timer or precision threshold is needed to force completion. -/
theorem History.deadline (h : History I A lam fs s) (fixed : A x = true)
    {D : Rat} (bound : ∀ y, I.d x y ≤ D) : time fs ≤ D := by
  cases h with
  | beginRun =>
    change (0 : Rat) ≤ D
    exact Rat.le_trans (I.nonneg x x) (bound x)
  | @event fs s o prev ok =>
    obtain ⟨y,sep⟩ := other prev.sound ok x
    have a := prev.sound.advance ok
    have le := a.feasible x y sep
    have pos := a.elapsed y
    have hx := prev.clock fixed
    have up := bound y
    rw [time_next]
    have e : (s.advance I o.1).age x = s.age x + o.1 := by
      simp [State.advance,State.increase,always_active prev.sound fixed]
    rw [e,hx] at le
    grind

end Orienteering.Growth
