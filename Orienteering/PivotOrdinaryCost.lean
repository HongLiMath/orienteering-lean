import Orienteering.PivotOrdinary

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


theorem base_cost (p : Pruned h H xs) (fixed : A x) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (links : Links I A H anchors φ c) :
    cost I (real I H fs xs) + 2*prices fs (met (members anchors)) + 2*prices fs (unit H anchors) ≤
      2*prices fs (met (members xs)) + c := by
  have nilp (s : State V) (t : Rat) : period s t (fun _ => 0) = 0 := by
    unfold period
    simp only [Rat.zero_mul,sum_zero]
  have nils : prices fs (fun _ => 0) = 0 := by simp only [prices,nilp,sum_zero]
  have rate (d : Frame V) (md : d ∈ fs) := ordinary_rate p fixed span paths links md
  have bill := integrate_connected (g:=fun D => Path.count D (real I H fs xs))
    (c:=fun _ => 0) (a:=unit H anchors) (f:=met (members anchors))
    (b:=met (members xs)) (k:=fun _ => 0) (j:=φ) fs (by
      intro d m
      simp only [nilp,Rat.mul_zero,Rat.add_zero]
      exact rate d m)
  have actual : ∀ e ∈ real I H fs xs, (graph fs).edge e.1 e.2 :=
    fun e me => (real_edges e me).2.2
  rw [h.price_length actual,nils] at bill
  have le := links.bound h
  unfold cost
  grind


end Pivot
end
end Orienteering.Growth.Completion
