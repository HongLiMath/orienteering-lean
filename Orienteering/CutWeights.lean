import Orienteering.GrowthMonotone

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

/-- Keep the entire metric. Only the initial penalty of a vertex
outside the core changes. Such a vertex may still mediate a merge. -/
def muted (I : Instance V) (p : V → Bool) : Instance V :=
  {I with
    w := fun z => if p z then I.w z else 0
    positive := fun z => by split; exact I.positive _; exact Rat.le_refl}

omit [DecidableEq V] in
theorem sound_of_muted (a : Sound (muted I p) A s) : Sound I A s :=
  ⟨a.nodup,a.listed,a.root,a.marked,a.permanent,a.balance,a.spent,a.elapsed,a.feasible⟩

theorem span_of_muted (a : Span (muted I p) A s t) : Span I A s t :=
  ⟨sound_of_muted a.initial,a.nonneg,sound_of_muted a.last,
    fun ht => ⟨(a.clean ht).edges,(a.clean ht).funds⟩⟩

theorem action_of_muted (h : Action (muted I p) s q) : Action I s q := by
  cases h with
  | retire x => exact .retire x
  | merge ne tight => exact .merge ne tight

theorem course_of_muted (h : Course (muted I p) A n s t q) : Course I A n s t q := by
  induction h with
  | finish sp clear => exact .finish (span_of_muted sp) ⟨clear.edges,clear.funds⟩
  | more sp le act _ ih => exact .more (span_of_muted sp) le (action_of_muted act) ih

theorem muted_start (I : Instance V) (A p : V → Bool) (pos : 0 ≤ lam) :
    Dominates I (start (muted I p) A lam) (start I A lam) := by
  refine ⟨fun _ _ e => e,fun _ => Rat.le_refl,?_⟩
  intro r m _
  simp only [groupSum,reserveAt,start,id_eq,column_eq,if_true]
  rw [single_sum I.once,if_pos (I.complete r)]
  apply Rat.mul_le_mul_of_nonneg_left _ pos
  change (if p r then I.w r else 0) ≤ I.w r
  split
  · exact Rat.le_refl
  exact I.positive r

theorem mute_order (I : Instance V) (p : V → Bool) (fixed : A x = true)
    (pos : 0 ≤ lam) (clock : 0 ≤ t) :
    Dominates I (sample (muted I p) A lam t) (sample I A lam t) := by
  obtain ⟨_,_,r⟩ := sample_course (muted I p) fixed pos clock
  obtain ⟨_,_,q⟩ := sample_course I fixed pos clock
  exact compare_courses (fun _ m => m) (course_of_muted r) q (muted_start I A p pos)

end Orienteering.Growth.Cuts
