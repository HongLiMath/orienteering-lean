import Orienteering.PivotContact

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

def rate (K : List V) (v : V) (d : Frame V) : Rat :=
  (units K d.before v : Rat) * d.move.1

def loss (K : List V) (fs : List (Frame V)) (v : V) : Rat :=
  total (rate K v) fs

theorem live_degree (hist : History I A lam fs s) (p : During I A H fs xs v)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H vs) (stage : Stage I H fs d.before w)
    (rep : ∀ z ∈ vs, ∃ u ∈ anchors, A u ∧ w.name z = w.name u) (m : d ∈ fs) (sub : keep I H fs ⊆ xs) (away : ∀ w ∈ keep I H fs, ¬ S w) :
    mass (crossing d.before (real I H fs xs)) (groups d.before (members xs) true) +
      2*chainUnit (groups d.before (members xs) true) v S + 2 ≤
      2 * (counted d.before H anchors (members xs)).length + units (keep I H fs) d.before v := by
  have size := rank p.pres (p.pins fixed) stage
    (proxies_rank p.pins (hist.snapshot m).sound stage paths rep)
  rw [List.length_map,List.length_append] at size
  have ub := incidence_raw (hist.snapshot m).sound H fs xs
  have lb := idle_le hist p fixed span m sub away
  dsimp only at ub lb
  omega

theorem live_rate (hist : History I A lam fs s) (p : During I A H fs xs v) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H vs) (stage : Stage I H fs d.before w)
    (rep : ∀ z ∈ vs, ∃ u ∈ anchors, A u ∧ w.name z = w.name u) (m : d ∈ fs) (alive : v ∈ xs) (sub : keep I H fs ⊆ xs) (away : ∀ w ∈ keep I H fs, ¬ S w) :
    period d.before d.move.1 (fun D => Path.count D (real I H fs xs)) +
      2*period d.before d.move.1 (onChain S v) +
      2*period d.before d.move.1 (unit H anchors) + 2*d.move.1 ≤
      2*period d.before d.move.1 (met (members xs)) + rate (keep I H fs) v d := by
  have kept : ∀ e ∈ real I H fs xs, members xs e.1 ∧ members xs e.2 :=
    fun e me => ⟨(real_edges e me).1,(real_edges e me).2.1⟩
  have miss (r : V) (no : ¬ hits (members xs) (d.before.cell r)) :
      unit H anchors (d.before.cell r) = 0 := by
    apply if_neg
    rintro ⟨⟨u,used,mem⟩,_⟩
    exact no ⟨u,p.used used,mem⟩
  rw [degree_rate _ _ _ _ kept,chain_rate (hist.snapshot m).sound _ (F := members xs) alive,met_rate,period_groups _ _ (members xs) _ miss]
  have ub := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (live_degree hist p fixed span paths stage rep m sub away)) (hist.snapshot m).delay
  simp only [counted,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  have eq := congrArg (fun a : Rat => a * d.move.1)
    (remaining H anchors (groups d.before (members xs) true))
  dsimp only at eq
  rw [Rat.add_mul] at eq
  unfold rate
  grind

theorem linked_rate (hist : History I A lam fs s) (p : During I A H fs xs v)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (links : Links I A H anchors φ c)
    (m : d ∈ fs) (alive : v ∈ xs) (sub : keep I H fs ⊆ xs) (away : ∀ w ∈ keep I H fs, ¬ S w) :
    period d.before d.move.1 (fun D => Path.count D (real I H fs xs)) +
      2*period d.before d.move.1 (onChain S v) +
      2*period d.before d.move.1 (unit H anchors) +
      2*period d.before d.move.1 (met (members anchors)) ≤
      2*period d.before d.move.1 (met (members xs)) + rate (keep I H fs) v d +
      period d.before d.move.1 φ := by
  obtain ⟨w,r⟩ := stage hist H m
  obtain ⟨ys,rep,cov,le⟩ := links.proxies r (hist.snapshot m).sound (hist.snapshot m).delay
  have h := live_rate hist p fixed span paths r rep m alive sub away
  have transfer := preserved H d.before (hist.snapshot m).delay cov
  grind



end Contact
end Pivot
end
end Orienteering.Growth.Completion
