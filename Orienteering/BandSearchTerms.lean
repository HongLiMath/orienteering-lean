import Orienteering.BandSearchTables

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

variable {A : V → Bool} {C : Nat}

omit [DecidableEq V] in
theorem group_count (js : List (Group V)) (ne : ∀ j ∈ js, j.qs ≠ []) :
    js.length ≤ (js.flatMap Group.qs).length := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    have h : 0 < j.qs.length := by
      cases e : j.qs with
      | nil => exact False.elim (ne j (.head _) e)
      | cons => exact Nat.succ_pos _
    have := ih (fun k m => ne k (.tail _ m))
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

omit [DecidableEq V] in
theorem metric_bound (I : Instance V) (ps : Pairs V) (le : ∀ e ∈ ps, I.d e.1 e.2 ≤ κ) :
    total (metric I) ps ≤ (ps.length:Rat)*κ := by
  induction ps with
  | nil => simp only [List.length_nil,total]; grind
  | cons e es ih =>
    have := ih (fun _ m => le _ (.tail _ m))
    have head : metric I e ≤ κ := le _ (.head _)
    rw [total,List.length_cons,Rat.natCast_add]
    grind

def budget (M K C : Nat) := M*K+4*C

omit [DecidableEq V] in
theorem terms (all : ∀ j ∈ d.groups, Local I A anchors κ α j)
    (gp : 0 ≤ g) (ratio : κ = (K:Rat)*g) (units : α ≤ (C:Rat)*g)
    (size : d.units + d.transitions.length ≤ M) :
    d.groups.length ≤ M ∧
    total (metric I) (d.groups.flatMap Group.qs) + 4*α ≤ (budget M K C:Rat)*g := by
  have h : (d.groups.flatMap Group.qs).length ≤ M :=
    Nat.le_trans (Nat.le_add_right d.units _) size
  refine ⟨Nat.le_trans (group_count _ (fun _ m => (all _ m).nonempty)) h,?_⟩
  have kp : 0 ≤ κ := ratio.symm ▸ Rat.mul_nonneg Rat.natCast_nonneg gp
  have ds : ∀ e ∈ d.groups.flatMap Group.qs, I.d e.1 e.2 ≤ κ := by
    intro e m
    obtain ⟨j,mj,me⟩ := List.mem_flatMap.mp m
    have job := all _ mj
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp (job.terms _ me).2.2.2
    have := job.diam _ _ l r
    grind
  have upper := Rat.le_trans (metric_bound I _ ds)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) kp)
  rw [ratio,← Rat.mul_assoc] at upper
  rw [budget,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc ((4:Nat):Rat)]
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
