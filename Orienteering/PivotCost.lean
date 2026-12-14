import Orienteering.PivotRate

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

theorem local_cost (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (p : During I A H fs xs v) (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (alive : v ∈ xs) (away : ¬ S x) :
    cost I (real I H fs xs) + 2*chainPrice I rows S v + 2*prices fs (unit H anchors) + 2*time fs ≤
      2*priceOn I rows (members xs) + prices fs (across x v) := by
  have ub := integrate_local fs (fun _ m => local_rate hist p fixed span paths m alive away)
  have actual : ∀ e ∈ real I H fs xs, (graph fs).edge e.1 e.2 :=
    fun e me => (real_edges e me).2.2
  rw [hist.price_length actual,price_chain l,l.met_eq] at ub
  exact ub

/-- The charge for a deletion is confined to cuts separating it from any
permanent vertex. The same ordinary time credit survives. -/
theorem local_comparison (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (p : During I A H fs xs v) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (pin : A z) (away : ¬ S z) (y : V) (zs : List V)
    {μ err : Rat} (allocation : Allocation I T (vertices x y zs) rows μ err)
    (trace : Blocks T (finish I H fs).graph full M)
    (pt : Point T (finish I H fs).graph (finish I H fs).graph M (members xs) S v) :
    2*cost I (real I H fs xs) + 4*prices fs (unit H anchors) + 4*time fs ≤ 2*length I x y zs +
      4*μ*(rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
      surcharge I rows fs x y zs + 4*((I.vertices.length : Rat)*err) + 2*prices fs (across z v) := by
  have dual := (l.comparison hist x y zs (List.nil_sublist _)).spec.1
  have sz : ∀ u, s.rep u = s.rep z := fun u => (span u).trans (span z).symm
  have deg := local_cost hist l p pin sz paths pt.live away
  have pay := payment pt allocation (by
    intro w
    by_cases hit : M w
    · exact .inl hit
    exact .inr (.inl (trace.cover trivial hit)))
  rw [Strip.actual,Rat.mul_assoc 4 μ]
  unfold surcharge
  grind


end Pivot
end
end Orienteering.Growth.Completion
