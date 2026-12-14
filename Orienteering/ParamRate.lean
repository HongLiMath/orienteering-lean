import Orienteering.ParamTotal
import Orienteering.GrowthDual

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

/-- Prices can be tested against any bounded nonnegative function of a
block. A weight on the entire vertex set is irrelevant after completion. -/
structure Weights (g : Region V → Rat) : Prop where
  zero : g full = 0
  bounded : ∀ D, 0 ≤ g D ∧ g D ≤ 1

def rate (s : State V) (g : Region V → Rat) := period s 1 g

theorem rate_scale (s : State V) (g : Region V → Rat) (t : Rat) :
    period s t g = t * rate s g := by
  unfold rate period
  rw [← total_scale]
  apply congr_total
  intro r _
  unfold State.increase
  split <;> grind

theorem rate_bounds (s : State V) (w : Weights g) :
    0 ≤ rate s g ∧ rate s g ≤ (s.roots.length : Rat) := by
  let f := fun r => g (s.cell r) * s.increase 1 r
  have b (r) : 0 ≤ f r ∧ f r ≤ 1 := by
    have := w.bounded (s.cell r)
    simp only [f,State.increase]
    split <;> grind
  change 0 ≤ total f s.roots ∧ total f s.roots ≤ _
  generalize s.roots = rs
  induction rs with
  | nil => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons r rs ih =>
    have := b r
    rw [total,List.length_cons,Rat.natCast_add]
    grind

theorem final_rate (a : Sound I A s) (stop : next I s = none) (fixed : A x = true)
    (w : Weights g) : rate s g = 0 := by
  have all := together a fixed stop
  refine Eq.trans (congr_total _ ?_) (sum_zero _)
  intro r _
  have eq : s.cell r = full := by
    funext z
    exact propext (iff_of_true ((all z).trans (all r).symm) trivial)
  rw [eq,w.zero,Rat.zero_mul]

def Agrees (s q : State V) :=
  (∀ i j, s.rep i = s.rep j ↔ q.rep i = q.rep j) ∧ (∀ i, s.active i ↔ q.active i)

omit [DecidableEq V] in
theorem Agrees.cell (h : Agrees s q) (x : V) : s.cell x = q.cell x := by
  funext z
  exact propext (h.1 z x)

/-- Representative names in the two executions need not agree. Sum over
pairs of representatives using the one-to-one correspondence of cells. -/
theorem rate_equal {B : V → Bool} (a : Sound I A s) (b : Sound I B q)
    (h : Agrees s q) (g : Region V → Rat) : rate s g = rate q g := by
  let f := fun u v => if v = q.rep u then g (s.cell u) * s.increase 1 u else 0
  have left : rate s g = total (fun u => total (f u) q.roots) s.roots := by
    refine congr_total _ ?_
    intro r _
    have one := single_sum b.nodup (q.rep r) (fun _ => g (s.cell r) * s.increase 1 r)
    rw [if_pos (b.listed r)] at one
    exact one.symm
  rw [left,swap]
  refine congr_total _ ?_
  intro v mv
  have one := single_sum a.nodup (s.rep v) (fun _ => g (q.cell v) * q.increase 1 v)
  rw [if_pos (a.listed v)] at one
  refine Eq.trans (congr_total _ ?_) one
  intro u mu
  have iff : v = q.rep u ↔ u = s.rep v := by
    have z := h.1 u v
    rw [a.root _ mu,b.root _ mv] at z
    exact Eq.comm.trans z.symm
  by_cases e : v = q.rep u
  · have sEq : s.rep u = s.rep v := (h.1 u v).mpr (e.symm.trans (b.root _ mv).symm)
    have cEq : s.cell u = q.cell v := by
      rw [← h.cell v]
      funext z
      simp only [State.cell,sEq]
    have aEq : s.active u ↔ q.active v := by
      rw [← h.2 v]
      unfold State.active
      rw [sEq]
    simp only [f,if_pos e,if_pos (iff.mp e),cEq,State.increase,aEq]
  · simp only [f,if_neg e,if_neg (mt iff.mpr e)]

def ticks (η : Rat) (m : Nat) (t : Rat) :=
  total (fun k : Nat => if (k : Rat)*η < t then η else 0) (List.range m)

theorem tick_next (η : Rat) (m : Nat) (t : Rat) :
    ticks η (m+1) t = ticks η m t + if (m : Rat)*η < t then η else 0 := by
  simp only [ticks,List.range_succ,total_append,total,Rat.add_zero]

theorem ticks_all (step : 0 ≤ η) (endAt : (m : Rat)*η ≤ t) :
    ticks η m t = (m : Rat)*η := by
  induction m with
  | zero => simp [ticks,total,Rat.zero_mul]
  | succ n ih =>
    change ((↑(n+1) : Rat)*η) ≤ t at endAt
    rw [Rat.natCast_add,Rat.add_mul] at endAt
    rw [tick_next,ih (by grind),Rat.natCast_add,Rat.add_mul]
    split <;> grind

theorem ticks_bounds (step : 0 ≤ η) (lo : 0 ≤ t) (hi : t ≤ (m : Rat)*η) :
    t ≤ ticks η m t ∧ ticks η m t ≤ t+η := by
  induction m with
  | zero =>
    change t ≤ 0 * η at hi
    change t ≤ 0 ∧ 0 ≤ t+η
    grind
  | succ n ih =>
    rw [Rat.natCast_add,Rat.add_mul] at hi
    rw [tick_next]
    split
    · next lt =>
      rw [ticks_all step (show _ ≤ _ by grind)]
      grind
    · next no =>
      rw [Rat.add_zero]
      exact ih (Rat.not_lt.mp no)

end Orienteering.Growth.Param
