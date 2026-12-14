import Orienteering.CutSchedules

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

theorem local_start (I : Instance V) (A : V → Bool) (lam : Rat)
    (sub : ∀ v, S v → p v = true) :
    Local I S (start I A lam) (start (muted I p) A lam) := by
  refine ⟨fun _ _ _ e => e,fun _ _ => Rat.le_refl,?_⟩
  intro r _ hr _
  simp only [groupSum,reserveAt,start,id_eq,column_eq,if_true]
  rw [single_sum I.once,if_pos (I.complete r)]
  change lam * I.w r ≤ lam * (if p r then I.w r else 0)
  rw [if_pos (sub _ hr)]
  exact Rat.le_refl

/-- Simultaneous events are settled in each process before comparing
partitions. A block disjoint from the changed rewards survives intact. -/
theorem untouched (I : Instance V) (p : V → Bool) (fixed : A x = true)
    (pos : 0 ≤ lam) (clock : 0 ≤ t) (y : V)
    (away : ∀ z, (sample I A lam t).rep z = (sample I A lam t).rep y → p z = true) :
    let s := sample I A lam t
    let q := sample (muted I p) A lam t
    s.cell y = q.cell y ∧ s.age y = q.age y ∧ (s.active y ↔ q.active y) := by
  let s := sample I A lam t
  let q := sample (muted I p) A lam t
  obtain ⟨_,_,r⟩ := sample_course (muted I p) fixed pos clock
  obtain ⟨_,_,f⟩ := sample_course I fixed pos clock
  have co := course_of_muted r
  have g := mute_order I p fixed pos clock
  have full : Closed (s.cell y) s := by
    intro v w eq h
    exact eq.symm.trans h
  have sub : Closed (s.cell y) q := fun _ _ e m => full (g.refines e) m
  have h := compare_on full sub f co (local_start I A lam away)
  refine ⟨?_,Rat.le_antisymm (h.age _ rfl) (g.age y),?_,?_⟩
  · funext z
    apply propext
    exact ⟨fun eq => (h.refines (x := y) rfl (Eq.symm eq)).symm,fun eq => g.refines eq⟩
  · exact h.activity sub f.sound co.sound f.clean (z := y) rfl
  exact g.activity co.sound f.sound (fun _ m => m) co.clean y

end Orienteering.Growth.Cuts
