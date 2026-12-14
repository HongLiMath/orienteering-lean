import Orienteering.MarkedRules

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

/-- Count the active sides of the cut separating the permanent vertex
from the next deletion. When they are together the count is zero. -/
def edgeUnits (s : State V) (x v : V) : Nat :=
  if s.rep x = s.rep v then 0 else if s.active v then 2 else 1

theorem local_idle (hist : History I A lam fs s) (p : During I A H fs xs v)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x) (m : d ∈ fs) (away : ¬ S x) :
    let ac := groups d.before (members xs) true
    let cold := idle d.before H (members xs)
    2*cold.length + 2*chainUnit ac v S ≤ mass (crossing d.before (real I H fs xs)) cold + edgeUnits d.before x v := by
  let ac := groups d.before (members xs) true
  let cold := idle d.before H (members xs)
  let es := crossing d.before (real I H fs xs)
  let G := (finish I H fs).graph
  have all (D) (md : D ∈ cold) :
      Boundary G (members xs) es D ∧ (Leaf G (members xs) D → D v) := by
    obtain ⟨inG,no⟩ := List.mem_filter.mp md
    obtain ⟨r,_,met,off,rfl⟩ := in_groups.mp inG
    have rule := (hist.snapshot m).cold r (by simp at off; exact off)
    have unused := of_decide_eq_true no
    have conn := p.pres _ (tree hist H span).spanning
    exact ⟨real_boundary conn (p.pins fixed) (hist.safe fixed rule) met unused,p.mark rule unused⟩
  have sub : cold.Sublist (groups d.before (members xs) false) := List.filter_sublist
  have nd := List.nodup_append.mp (partition_nodup (F := members xs) (hist.snapshot m).sound)
  have apart := partition_apart d.before (members xs)
  have part : Apart cold := fun _ _ a b => apart
    (List.mem_append.mpr (.inr (sub.subset a))) (List.mem_append.mpr (.inr (sub.subset b)))
  have price := idle_mass (v := v) (nd.2.1.sublist sub) part
    (fun D md => (all D md).1) (fun D md => (all D md).2)
  dsimp only
  by_cases eq : d.before.rep x = d.before.rep v
  · have no : chainUnit ac v S = 0 := by
      apply if_neg
      rintro ⟨D,mem,dv,sb⟩
      obtain ⟨r,_,_,_,rfl⟩ := in_groups.mp mem
      exact away (sb (eq.trans dv))
    have lower : 2*cold.length ≤ mass es cold := by
      apply twice
      intro D md
      apply Nat.le_of_not_lt
      intro low
      have dv := (all D md).2 ((all D md).1.only low)
      obtain ⟨r,_,_,off,rfl⟩ := in_groups.mp (sub.subset md)
      have rule := (hist.snapshot m).cold r (by simp at off; exact off)
      exact hist.safe fixed rule (eq.trans dv)
    dsimp only [ac,cold,es] at no lower
    rw [no,edgeUnits,if_pos eq]
    omega
  by_cases live : d.before.active v
  · rw [edgeUnits,if_neg eq,if_pos live]
    exact marked_idle hist p fixed span m S
  have no : chainUnit ac v S = 0 := by
    apply if_neg
    rintro ⟨D,mem,dv,_⟩
    obtain ⟨r,_,_,on,rfl⟩ := in_groups.mp mem
    apply live
    unfold State.active
    rw [show d.before.rep v = d.before.rep r from dv]
    simpa [State.active] using on
  dsimp only [ac,cold,es] at no price
  rw [no,edgeUnits,if_neg eq,if_neg live]
  omega

theorem local_degree (hist : History I A lam fs s) (p : During I A H fs xs v)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (m : d ∈ fs) (away : ¬ S x) :
    mass (crossing d.before (real I H fs xs)) (groups d.before (members xs) true) +
      2*chainUnit (groups d.before (members xs) true) v S + 2 ≤
      2 * (counted d.before H anchors (members xs)).length + edgeUnits d.before x v := by
  obtain ⟨w,r⟩ := stage hist H m
  have size := rank p.pres (p.pins fixed) r
    (representatives p.pins (hist.snapshot m).sound r paths)
  rw [List.length_map,List.length_append] at size
  have ub := incidence_raw (hist.snapshot m).sound H fs xs
  have lb := local_idle hist p fixed span m away
  dsimp only at ub lb
  omega


end Pivot
end
end Orienteering.Growth.Completion
