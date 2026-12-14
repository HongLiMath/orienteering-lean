import Orienteering.PivotContactRate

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

open Cuts
variable {u : V} {vs ys : List V} {φ : Region V → Rat} {c : Rat}

namespace Contact
theorem integrate_connected {g a b c f j : Region V → Rat} {k : Frame V → Rat} (ds : List (Frame V))
    (ub : ∀ d ∈ ds, period d.before d.move.1 g + 2*period d.before d.move.1 c + 2*period d.before d.move.1 a + 2*period d.before d.move.1 f ≤
      2*period d.before d.move.1 b + k d + period d.before d.move.1 j) :
    prices ds g + 2*prices ds c + 2*prices ds a + 2*prices ds f ≤ 2*prices ds b + total k ds + prices ds j := by
  induction ds with
  | nil => change (0 : Rat) + 2*0 + 2*0 + 2*0 ≤ 2*0 + 0 + 0; grind
  | cons d ds ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp ub
    specialize ih later
    change period d.before d.move.1 g + prices ds g + 2*(period d.before d.move.1 c + prices ds c) +
      2*(period d.before d.move.1 a + prices ds a) + 2*(period d.before d.move.1 f + prices ds f) ≤
      2*(period d.before d.move.1 b + prices ds b) + (k d + total k ds) +
      (period d.before d.move.1 j + prices ds j)
    grind



theorem linked_cost (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (p : During I A H fs xs v) (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (links : Links I A H anchors φ c) (alive : v ∈ xs) (sub : keep I H fs ⊆ xs) (away : ∀ w ∈ keep I H fs, ¬ S w) :
    cost I (real I H fs xs) + 2*chainPrice I rows S v + 2*prices fs (unit H anchors) + 2*prices fs (met (members anchors)) ≤
      2*priceOn I rows (members xs) + loss (keep I H fs) fs v + c := by
  have ub := integrate_connected fs (fun _ m => linked_rate hist p fixed span paths links m alive sub away)
  have actual : ∀ e ∈ real I H fs xs, (graph fs).edge e.1 e.2 :=
    fun e me => (real_edges e me).2.2
  rw [hist.price_length actual,price_chain l,l.met_eq (members xs)] at ub
  have bound := links.bound hist
  unfold loss
  unfold cost
  grind

/-- Contact charges are measured on the original metric. They do not require
any change to the emitted graph or its deletion order. -/
theorem linked_comparison (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (p : During I A H fs xs v) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (links : Links I A H anchors φ c) (pin : A z)
    (old : ∀ w, ¬ members (keep I H fs) w → Covered T (members (keep I H fs)) w)
    (sub : Sub (members (keep I H fs)) (rest (members xs) (one v))) (y : V) (zs : List V)
    {μ err : Rat} (allocation : Allocation I T (vertices x y zs) rows μ err)
    (trace : Blocks T (finish I H fs).graph full M)
    (pt : Point T (finish I H fs).graph (finish I H fs).graph M (members xs) S v) :
    2*cost I (real I H fs xs) + 4*prices fs (unit H anchors) + 4*prices fs (met (members anchors)) ≤ 2*length I x y zs +
      4*μ*(rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
      surcharge I rows fs x y zs + 4*((I.vertices.length : Rat)*err) + 2*loss (keep I H fs) fs v + 2*c := by
  have dual := (l.comparison hist x y zs (List.nil_sublist _)).spec.1
  have sz : ∀ u, s.rep u = s.rep z := fun u => (span u).trans (span z).symm
  have deg := linked_cost hist l p pin sz paths links pt.live (S:=rest S (members (keep I H fs)))
    (fun {_} w => (sub w).1) (fun _ w a => a.2 w)
  have pay := retained_payment pt allocation (by
    intro w
    by_cases hit : M w
    · exact .inl hit
    exact .inr (.inl (trace.cover trivial hit))) old sub
  rw [Strip.actual,Rat.mul_assoc 4 μ]
  unfold surcharge
  grind




end Contact
end Pivot
end
end Orienteering.Growth.Completion
