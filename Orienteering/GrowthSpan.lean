import Orienteering.GrowthRun

namespace Orienteering.Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

/-- A snapshot is taken after exhausting the events at its time. -/
structure Clear (I : Instance V) (s : State V) : Prop where
  edges : ∀ u v, s.rep u ≠ s.rep v → s.age u + s.age v < I.d u v
  funds : ∀ u, s.active u → s.fixed (s.rep u) = false → 0 < s.cash (s.rep u)

theorem advance_zero (I : Instance V) (s : State V) : s.advance I 0 = s := by
  cases s
  simp only [State.advance,column_eq,State.increase]
  congr 1 <;> funext z <;> split <;> grind

theorem advance_add (I : Instance V) (s : State V) (a b : Rat) :
    (s.advance I a).advance I b = s.advance I (a+b) := by
  simp only [State.advance,column_eq,State.increase,State.active]
  congr 1 <;> funext z <;> split <;> grind

theorem cash_at (s : State V) (I : Instance V) (t : Rat) (r : V) :
    (s.advance I t).cash r =
      if r ∈ s.live ∧ s.fixed r = false then s.cash r - t else s.cash r := by
  simp [State.advance]

theorem age_at (s : State V) (I : Instance V) (t : Rat) (r : V) :
    (s.advance I t).age r = s.age r + s.increase t r := by
  simp [State.advance]

theorem fresh (a : Sound I A s) (ok : next I s = some o) (pos : 0 < o.1) :
    Clear I s := by
  constructor
  · intro u v ne
    have old := a.feasible u v ne
    have pay := admissible a ok ne
    by_cases active : s.active u ∨ s.active v
    · simp only [State.increase,State.gap] at pay
      split at pay <;> split at pay <;> grind
    by_cases eq : s.age u + s.age v = I.d u v
    · have zero : s.gap I u v = 0 := by unfold State.gap; grind
      have e : link I s u v = some (0,.join u v) := by
        simp only [link,if_neg ne,if_neg (show ¬(s.active u ∧ s.active v) by grind),zero]
        exact if_pos (by simp)
      have bad : o.1 ≤ 0 := (chosen ok).2.2 _ (link_in e)
      grind
    grind
  · intro v live fin
    have le := affordable ok live fin
    grind

/-- A span contains no event in its open interior. The final time may
contain a tight edge or an exhausted block. -/
structure Span (I : Instance V) (A : V → Bool) (s : State V) (t : Rat) : Prop where
  initial : Sound I A s
  nonneg : 0 ≤ t
  last : Sound I A (s.advance I t)
  clean : 0 < t → Clear I s

variable {u v : Rat}

theorem Span.sound (sp : Span I A s t) (lo : 0 ≤ u) (le : u ≤ t) :
    Sound I A (s.advance I u) := by
  have a := sp.initial
  have b := sp.last
  refine ⟨a.nodup,a.listed,a.root,a.marked,a.permanent,?_,?_,?_,?_⟩
  · intro z
    have upper : 0 ≤ (s.advance I t).cash (s.rep z) := b.balance z
    change 0 ≤ (s.advance I u).cash (s.rep z)
    rw [cash_at] at upper ⊢
    split at upper <;> split <;> grind
  · intro z idle
    change ¬ s.active z at idle
    have no : s.rep z ∉ s.live := idle
    simp [State.advance,no,a.spent z idle]
  · intro z
    have := a.elapsed z
    rw [age_at,State.increase]
    split <;> grind
  · intro x y sep
    have last := b.feasible x y sep
    by_cases p : s.active x <;> by_cases q : s.active y <;>
      simp only [age_at,State.increase,p,q,if_true,if_false] at last ⊢ <;> grind

theorem Span.clear (sp : Span I A s t) (lo : 0 ≤ u) (lt : u < t) :
    Clear I (s.advance I u) := by
  have clean := sp.clean (by grind)
  constructor
  · intro x y sep
    have last := sp.last.feasible x y sep
    have start := clean.edges x y sep
    by_cases p : s.active x <;> by_cases q : s.active y <;>
      simp only [age_at,State.increase,p,q,if_true,if_false] at last ⊢ <;> grind
  · intro x live fin
    have a := sp.last.balance x
    have mem : s.rep x ∈ s.live := live
    change s.fixed (s.rep x) = false at fin
    simp only [State.advance,column_eq,mem,fin,true_and,if_true] at a ⊢
    grind

theorem Span.front (sp : Span I A s t) (lo : 0 ≤ u) (le : u ≤ t) : Span I A s u :=
  ⟨sp.initial,lo,sp.sound lo le,fun _ => sp.clean (by grind)⟩

theorem Span.back (sp : Span I A s t) (lo : 0 ≤ u) (le : u ≤ t) :
    Span I A (s.advance I u) (t-u) := by
  refine ⟨sp.sound lo le,by grind,?_,fun _ => sp.clear lo (by grind)⟩
  rw [advance_add,show u + (t-u) = t by grind]
  exact sp.last

theorem whole_span (a : Sound I A s) (ok : next I s = some o) : Span I A s o.1 :=
  ⟨a,delay a ok,a.advance ok,fresh a ok⟩

theorem terminal_span (a : Sound I A s) (stop : next I s = none) (fixed : A x = true)
    (pos : 0 ≤ t) : Span I A s t ∧ Clear I (s.advance I t) := by
  have eq := together a fixed stop
  have all (z) : s.fixed (s.rep z) = true := (a.marked z).mpr ⟨_,fixed,(eq z).symm⟩
  have clean (u : Rat) : Clear I (s.advance I u) := by
    constructor
    · intro i j sep
      exact (sep ((eq i).trans (eq j).symm)).elim
    · intro z _ fin
      change s.fixed (s.rep z) = false at fin
      rw [all] at fin
      contradiction
  have initial : Clear I s := by simpa only [advance_zero] using clean 0
  refine ⟨⟨a,pos,?_,fun _ => initial⟩,clean _⟩
  refine ⟨a.nodup,a.listed,a.root,a.marked,a.permanent,?_,?_,?_,?_⟩
  · intro v
    simp [State.advance,all]
    exact a.balance _
  · intro v idle
    exact (idle (a.permanent v (all v))).elim
  · intro v
    rw [age_at,State.increase]
    have := a.elapsed v
    split <;> grind
  · intro u v sep
    exact (sep ((eq u).trans (eq v).symm)).elim

end Orienteering.Growth
