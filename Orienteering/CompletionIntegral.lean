import Orienteering.CompletionCover
import Orienteering.GrowthBound

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Classical
noncomputable section
variable {h : History I A lam fs s} {anchors : List V} {d : Frame V}

def unit (H : Pairs V) (anchors : List V) (D : Region V) : Rat :=
  if credit H anchors D then 1 else 0

omit [DecidableEq V] in
theorem remaining (H : Pairs V) (anchors : List V) (cs : Cells V) :
    ((cs.filter fun D => decide (¬ credit H anchors D)).length : Rat) +
      total (unit H anchors) cs = cs.length := by
  induction cs with
  | nil => simp [total,Rat.add_zero]
  | cons D cs ih =>
    by_cases a : credit H anchors D <;>
      simp only [List.filter_cons,decide_eq_true_eq,total,unit,a,not_true_eq_false,
        not_false_eq_true,if_true,if_false,List.length_cons,Rat.natCast_add] <;> grind

theorem rate (p : Pruned h H xs) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H anchors) (m : d ∈ fs) :
    period d.before d.move.1 (fun D => Path.count D (real I H fs xs)) + 2*d.move.1 +
      2*period d.before d.move.1 (unit H anchors) ≤
      2*period d.before d.move.1 (met (members xs)) := by
  have kept : ∀ e ∈ real I H fs xs, members xs e.1 ∧ members xs e.2 :=
    fun e me => ⟨(real_edges e me).1,(real_edges e me).2.1⟩
  have miss (r : V) (no : ¬ hits (members xs) (d.before.cell r)) :
      unit H anchors (d.before.cell r) = 0 := by
    apply if_neg
    rintro ⟨⟨u,used,mem⟩,_⟩
    exact no ⟨u,p.used used,mem⟩
  rw [degree_rate _ _ _ _ kept,met_rate,period_groups _ _ (members xs) _ miss]
  have ub := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (degree p fixed span paths m)) (h.snapshot m).delay
  simp only [counted,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  have eq := congrArg (fun a : Rat => a * d.move.1)
    (remaining H anchors (groups d.before (members xs) true))
  dsimp only at eq
  rw [Rat.add_mul] at eq
  grind

theorem integrate {g a b : Region V → Rat} (ds : List (Frame V))
    (ub : ∀ d ∈ ds, period d.before d.move.1 g + 2*d.move.1 + 2*period d.before d.move.1 a ≤
      2*period d.before d.move.1 b) :
    prices ds g + 2*time ds + 2*prices ds a ≤ 2*prices ds b := by
  induction ds with
  | nil => change (0 : Rat) + 2*0 + 2*0 ≤ 2*0; grind
  | cons d ds ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp ub
    specialize ih later
    change period d.before d.move.1 g + prices ds g + 2*(d.move.1 + time ds) +
      2*(period d.before d.move.1 a + prices ds a) ≤
      2*(period d.before d.move.1 b + prices ds b)
    grind

theorem forest_cost (p : Pruned h H xs) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H anchors) :
    cost I (real I H fs xs) + 2*time fs + 2*prices fs (unit H anchors) ≤
      2*prices fs (met (members xs)) := by
  have ub := integrate fs (fun _ m => rate p fixed span paths m)
  have actual : ∀ e ∈ real I H fs xs, (graph fs).edge e.1 e.2 :=
    fun e me => (real_edges e me).2.2
  rw [h.price_length actual] at ub
  exact ub

open Prune.Path
theorem comparison {rows : V → List (Atom V)} (l : Ledger I A lam fs s rows)
    (p : Pruned h H xs) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H anchors) (y : V) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs) :
    cost I (real I H fs xs) + 2*prices fs (unit H anchors) ≤ length I x y zs +
      2*lam*(value I xs - reward I x y zs) - slack I.d (I.vertices.flatMap rows) x y zs := by
  let X := vertices x y zs
  have spec := l.comparison h x y zs (List.nil_sublist _)
  have ends := l.endpoints h (D := X) (x := x) (y := y) (.head _)
    (.tail _ (List.mem_append.mpr (.inr (.head _))))
  have timing := spec.endpoints_paid ends
  have equation := spec.spec.1
  have trace := p.all
  have degrees := forest_cost p fixed span paths
  rw [l.met_eq] at degrees
  have pay := ordinary_payment (F := members xs) (l.allocation h (X := X) incl) (by
    intro w
    by_cases m : members xs w
    · exact .inl m
    exact .inr (.inl (trace.cover trivial m)))
  dsimp only [X] at equation timing pay ⊢
  rw [Strip.same_value,Strip.actual]
  unfold members at pay degrees
  rw [Rat.mul_assoc 2 lam]
  grind

end

end Orienteering.Growth.Completion
