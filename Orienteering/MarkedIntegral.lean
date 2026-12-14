import Orienteering.MarkedIdle
import Orienteering.LeafSharp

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

theorem marked_rate (hist : History I A lam fs s) (p : During I A H fs xs v) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H anchors) (m : d ∈ fs) (alive : v ∈ xs) (S : Region V) :
    period d.before d.move.1 (fun D => Path.count D (real I H fs xs)) +
      2*period d.before d.move.1 (onChain S v) +
      2*period d.before d.move.1 (unit H anchors) ≤
      2*period d.before d.move.1 (met (members xs)) := by
  have kept : ∀ e ∈ real I H fs xs, members xs e.1 ∧ members xs e.2 :=
    fun e me => ⟨(real_edges e me).1,(real_edges e me).2.1⟩
  have miss (r : V) (no : ¬ hits (members xs) (d.before.cell r)) :
      unit H anchors (d.before.cell r) = 0 := by
    apply if_neg
    rintro ⟨⟨u,used,mem⟩,_⟩
    exact no ⟨u,p.used used,mem⟩
  rw [degree_rate _ _ _ _ kept,chain_rate (hist.snapshot m).sound _ (F := members xs) alive,met_rate,period_groups _ _ (members xs) _ miss]
  have ub := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (marked_degree hist p fixed span paths m S)) (hist.snapshot m).delay
  simp only [counted,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  have eq := congrArg (fun a : Rat => a * d.move.1)
    (remaining H anchors (groups d.before (members xs) true))
  dsimp only at eq
  rw [Rat.add_mul] at eq
  grind

theorem integrate_three {g a b c : Region V → Rat} (ds : List (Frame V))
    (ub : ∀ d ∈ ds, period d.before d.move.1 g + 2*period d.before d.move.1 c + 2*period d.before d.move.1 a ≤
      2*period d.before d.move.1 b) :
    prices ds g + 2*prices ds c + 2*prices ds a ≤ 2*prices ds b := by
  induction ds with
  | nil => change (0 : Rat) + 2*0 + 2*0 ≤ 2*0; grind
  | cons d ds ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp ub
    specialize ih later
    change period d.before d.move.1 g + prices ds g + 2*(period d.before d.move.1 c + prices ds c) +
      2*(period d.before d.move.1 a + prices ds a) ≤
      2*(period d.before d.move.1 b + prices ds b)
    grind


theorem marked_cost (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (p : During I A H fs xs v) (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (alive : v ∈ xs) (S : Region V) :
    cost I (real I H fs xs) + 2*chainPrice I rows S v + 2*prices fs (unit H anchors) ≤
      2*priceOn I rows (members xs) := by
  have ub := integrate_three fs (fun _ m => marked_rate hist p fixed span paths m alive S)
  have actual : ∀ e ∈ real I H fs xs, (graph fs).edge e.1 e.2 :=
    fun e me => (real_edges e me).2.2
  rw [hist.price_length actual,price_chain l,l.met_eq] at ub
  exact ub

theorem marked_comparison (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (p : During I A H fs xs v) (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (y : V) (zs : List V)
    {μ err : Rat} (allocation : Allocation I T (vertices x y zs) rows μ err)
    (trace : Blocks T (finish I H fs).graph full M)
    (pt : Point T (finish I H fs).graph (finish I H fs).graph M (members xs) S v) :
    2*cost I (real I H fs xs) + 4*prices fs (unit H anchors) ≤ 2*length I x y zs +
      4*μ*(rewardSet I (rest (members xs) (one v)) - reward I x y zs) +
      surcharge I rows fs x y zs + 4*((I.vertices.length : Rat)*err) := by
  have dual := (l.comparison hist x y zs (List.nil_sublist _)).spec.1
  have deg := marked_cost hist l p fixed span paths pt.live S
  have pay := payment pt allocation (by
    intro w
    by_cases hit : M w
    · exact .inl hit
    exact .inr (.inl (trace.cover trivial hit)))
  rw [Strip.actual,Rat.mul_assoc 4 μ]
  unfold surcharge
  grind

end

end Orienteering.Growth.Completion
