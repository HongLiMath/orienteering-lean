import Orienteering.PivotPayment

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

theorem base_degree (p : Pruned h H xs) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H vs) (stage : Stage I H fs d.before w)
    (rep : ∀ z ∈ vs, ∃ u ∈ anchors, A u ∧ w.name z = w.name u) (m : d ∈ fs) :
    mass (crossing d.before (real I H fs xs)) (groups d.before (members xs) true) + 2 ≤
      2 * (counted d.before H anchors (members xs)).length := by
  have size := rank (fun _ a => p.cuts.connected a) (p.fixed fixed) stage
    (proxies_rank (fun _ m => p.fixed m) (h.snapshot m).sound stage paths rep)
  rw [List.length_map,List.length_append] at size
  have ub := incidence p fixed span m
  dsimp only at ub
  omega
theorem base_rate (p : Pruned h H xs) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H vs) (stage : Stage I H fs d.before w)
    (rep : ∀ z ∈ vs, ∃ u ∈ anchors, A u ∧ w.name z = w.name u) (m : d ∈ fs) :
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
    (Rat.natCast_le_natCast.mpr (base_degree p fixed span paths stage rep m)) (h.snapshot m).delay
  simp only [counted,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  have eq := congrArg (fun a : Rat => a * d.move.1)
    (remaining H anchors (groups d.before (members xs) true))
  dsimp only at eq
  rw [Rat.add_mul] at eq
  grind

theorem ordinary_rate (p : Pruned h H xs) (fixed : A x) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (links : Links I A H anchors φ c)
    (m : d ∈ fs) :
    period d.before d.move.1 (fun D => Path.count D (real I H fs xs)) +
      2*period d.before d.move.1 (unit H anchors) +
      2*period d.before d.move.1 (met (members anchors)) ≤
      2*period d.before d.move.1 (met (members xs)) + period d.before d.move.1 φ := by
  obtain ⟨w,r⟩ := stage h H m
  obtain ⟨ys,rep,cov,le⟩ := links.proxies r (h.snapshot m).sound (h.snapshot m).delay
  have core := base_rate p fixed span paths r rep m
  have transfer := preserved H d.before (h.snapshot m).delay cov
  grind


end Pivot
end
end Orienteering.Growth.Completion
