import Orienteering.ParamRange

namespace Orienteering.Growth.Param

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {s q : State V} {x y : V} {w v : Range} {t u z : Rat}

structure Cursor (V : Type) where
  state : State V
  time : Rat

def tick (I : Instance V) (p : Cursor V) : Cursor V :=
  match next I p.state with
  | none => p
  | some o => if o.1 ≤ p.time then ⟨step I p.state o,p.time-o.1⟩ else p

def replay (I : Instance V) (p : Cursor V) : Nat → Cursor V
  | 0 => p
  | n+1 => tick I (replay I p n)

def execute (I : Instance V) (A : V → Bool) (t : Rat) (n : Nat) (z : Rat) :=
  replay I ⟨start I A z,t⟩ n

theorem replay_succ (I : Instance V) (p : Cursor V) (n : Nat) :
    replay I p (n+1) = replay I (tick I p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replay,ih,replay]

theorem frozen (I : Instance V) (p : Cursor V) (same : tick I p = p) (n : Nat) :
    replay I p n = p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replay,ih,same]

theorem readout (I : Instance V) (p : Cursor V) (n : Nat) :
    probe I p.state p.time n =
    (replay I p n).state.advance I (replay I p n).time := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [probe,replay_succ]
    split
    · next e =>
      have eq : tick I p = p := by simp [tick,e]
      rw [eq,frozen _ _ eq]
    · next o e =>
      split
      · next le =>
        have eq : tick I p = ⟨step I p.state o,p.time-o.1⟩ := by simp [tick,e,le]
        rw [eq]
        exact ih ⟨step I p.state o,p.time-o.1⟩
      · next no =>
        have eq : tick I p = p := by simp [tick,e,no]
        rw [eq,frozen _ _ eq]

/-- Discrete fields are shared on a range, while the numeric fields are
affine in the multiplier. -/
structure Same (s q : State V) : Prop where
  roots : s.roots = q.roots
  live : s.live = q.live
  rep : s.rep = q.rep
  fixed : s.fixed = q.fixed

structure Regular (w : Range) (p : Rat → Cursor V) : Prop where
  same : ∀ x y, In w x → In w y → Same (p x).state (p y).state
  age : ∀ x, Linear w (fun z => (p z).state.age x)
  cash : ∀ x, Linear w (fun z => (p z).state.cash x)
  time : Linear w (fun z => (p z).time)

variable {p : Rat → Cursor V}

omit [DecidableEq V] in
theorem Same.active (a : Same s q) (x : V) : s.active x ↔ q.active x := by
  unfold State.active
  rw [a.rep,a.live]

omit [DecidableEq V] in
theorem Regular.restrict (a : Regular w p) (sub : Within v w) : Regular v p :=
  ⟨fun x y m n => a.same x y (sub.inside m) (sub.inside n),
    fun x => (a.age x).restrict sub,fun x => (a.cash x).restrict sub,a.time.restrict sub⟩

omit [DecidableEq V] in
theorem Regular.congr (a : Regular w p) {r : Rat → Cursor V} (e : ∀ x, In w x → r x = p x) :
    Regular w r := by
  constructor
  · intro x y m n
    rw [e x m,e y n]
    exact a.same x y m n
  · exact fun z => (a.age z).congr (fun x m => by simp only [e x m])
  · exact fun z => (a.cash z).congr (fun x m => by simp only [e x m])
  · exact a.time.congr (fun x m => by simp only [e x m])

theorem initial_regular (I : Instance V) (A : V → Bool) (t : Rat) (w : Range) :
    Regular w (execute I A t 0) := by
  refine ⟨fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩,fun _ => Linear.const _ 0,?_,Linear.const _ t⟩
  intro x
  refine ⟨I.w x,0,?_⟩
  intro z _
  simp [execute,replay,start,Rat.add_zero,Rat.mul_comm]

def elapsed (I : Instance V) (p : Cursor V) (d : Rat) : Cursor V :=
  ⟨p.state.advance I d,p.time-d⟩

def applyEvent (I : Instance V) (p : Cursor V) (e : Event V) : Cursor V :=
  ⟨change I p.state e,p.time⟩

theorem Regular.elapsed (a : Regular w p) (m : In w u) {d : Rat → Rat} (h : Linear w d) :
    Regular w (fun z => elapsed I (p z) (d z)) := by
  refine ⟨fun x y l r => let g := a.same x y l r; ⟨g.roots,g.live,g.rep,g.fixed⟩,?_,?_,a.time.sub h⟩
  · intro x
    by_cases live : (p u).state.active x
    · apply ((a.age x).add h).congr
      intro z mz
      have yes := ((a.same u z m mz).active x).mp live
      simp [Param.elapsed,age_at,State.increase,yes]
    · apply (a.age x).congr
      intro z mz
      have no : ¬(p z).state.active x := fun k => live (((a.same u z m mz).active x).mpr k)
      simp [Param.elapsed,age_at,State.increase,no,Rat.add_zero]
  · intro x
    by_cases test : x ∈ (p u).state.live ∧ (p u).state.fixed x = false
    · apply ((a.cash x).sub h).congr
      intro z mz
      have same := a.same z u mz m
      simp only [Param.elapsed,cash_at,same.live,same.fixed,if_pos test]
    · apply (a.cash x).congr
      intro z mz
      have same := a.same z u mz m
      simp only [Param.elapsed,cash_at,same.live,same.fixed,if_neg test]

theorem Regular.event (a : Regular w p) (m : In w u) (e : Event V) :
    Regular w (fun z => applyEvent I (p z) e) := by
  cases e with
  | deactivate x =>
    refine ⟨?_,a.age,a.cash,a.time⟩
    intro x y hx hy
    have r := a.same x y hx hy
    constructor <;> simp [applyEvent,change,State.retire,r.rep,r.live,r.fixed,r.roots]
  | join x y =>
    refine ⟨?_,a.age,?_,a.time⟩
    · intro i j hi hj
      have r := a.same i j hi hj
      constructor <;> simp [applyEvent,change,State.merge,r.rep,r.live,r.fixed,r.roots]
    · intro r
      by_cases eq : r = (p u).state.rep x
      · apply ((a.cash ((p u).state.rep x)).add (a.cash ((p u).state.rep y))).congr
        intro z mz
        simp only [applyEvent,change,State.merge,column_eq,(a.same z u mz m).rep,if_pos eq]
      · apply (a.cash r).congr
        intro z mz
        simp only [applyEvent,change,State.merge,column_eq,(a.same z u mz m).rep,if_neg eq]

end Orienteering.Growth.Param
