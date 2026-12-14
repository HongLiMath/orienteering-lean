import Orienteering.PivotDegree

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Classical
noncomputable section
variable {h : History I A lam fs s} {anchors : List V} {d : Frame V}

open Prune.Path
variable {S M : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}


namespace Pivot

theorem edge_units (a : Sound I A s) (fixed : A x = true) (t : Rat) (v : V) :
    period s t (across x v) = (edgeUnits s x v : Rat) * t := by
  have live := a.permanent x ((a.marked x).mpr ⟨x,fixed,rfl⟩)
  rw [edge_period a,edgeUnits]
  by_cases eq : s.rep x = s.rep v
  · simp [eq]
  by_cases on : s.active v <;>
    simp [eq,State.increase,live,on] <;> grind

theorem local_rate (hist : History I A lam fs s) (p : During I A H fs xs v) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H anchors) (m : d ∈ fs) (alive : v ∈ xs) (away : ¬ S x) :
    period d.before d.move.1 (fun D => Path.count D (real I H fs xs)) +
      2*period d.before d.move.1 (onChain S v) +
      2*period d.before d.move.1 (unit H anchors) + 2*d.move.1 ≤
      2*period d.before d.move.1 (met (members xs)) + period d.before d.move.1 (across x v) := by
  have kept : ∀ e ∈ real I H fs xs, members xs e.1 ∧ members xs e.2 :=
    fun e me => ⟨(real_edges e me).1,(real_edges e me).2.1⟩
  have miss (r : V) (no : ¬ hits (members xs) (d.before.cell r)) :
      unit H anchors (d.before.cell r) = 0 := by
    apply if_neg
    rintro ⟨⟨u,used,mem⟩,_⟩
    exact no ⟨u,p.used used,mem⟩
  rw [degree_rate _ _ _ _ kept,chain_rate (hist.snapshot m).sound _ (F := members xs) alive,met_rate,period_groups _ _ (members xs) _ miss]
  have ub := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (local_degree hist p fixed span paths m away)) (hist.snapshot m).delay
  simp only [counted,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  have eq := congrArg (fun a : Rat => a * d.move.1)
    (remaining H anchors (groups d.before (members xs) true))
  dsimp only at eq
  rw [Rat.add_mul] at eq
  rw [edge_units (hist.snapshot m).sound fixed]
  grind

theorem integrate_local {g a b c k : Region V → Rat} (ds : List (Frame V))
    (ub : ∀ d ∈ ds, period d.before d.move.1 g + 2*period d.before d.move.1 c + 2*period d.before d.move.1 a + 2*d.move.1 ≤
      2*period d.before d.move.1 b + period d.before d.move.1 k) :
    prices ds g + 2*prices ds c + 2*prices ds a + 2*time ds ≤ 2*prices ds b + prices ds k := by
  induction ds with
  | nil => change (0 : Rat) + 2*0 + 2*0 + 2*0 ≤ 2*0 + 0; grind
  | cons d ds ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp ub
    specialize ih later
    change period d.before d.move.1 g + prices ds g + 2*(period d.before d.move.1 c + prices ds c) +
      2*(period d.before d.move.1 a + prices ds a) + 2*(d.move.1 + time ds) ≤
      2*(period d.before d.move.1 b + prices ds b) + (period d.before d.move.1 k + prices ds k)
    grind




end Pivot
end
end Orienteering.Growth.Completion
