import Orienteering.JointLayer

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Joint
open Classical Virtual
noncomputable section
variable {H' K : Pairs V} {ls ms vs' : List V} {δ : Rat}
  {h : History I A lam fs s} {P : Region V → Prop} {k : Nat}

theorem pending_degree (hist : History I A lam fs s) (p : Pending I A H fs xs v u)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Claim I A H P) (m : d ∈ fs)
    (ok : OnTime A H d.before u ∨ 1 ≤ k) (S : Region V) :
    mass (crossing d.before (real I H fs xs)) (groups d.before (members xs) true) +
      2*chainUnit (groups d.before (members xs) true) v S ≤
      2 * (keep d.before P (members xs)).length + k := by
  obtain ⟨w,r⟩ := stage hist H m
  have size := rank p.pres (p.pins fixed) r
    (reps p.pins (hist.snapshot m).sound r paths)
  rw [List.length_map,List.length_append] at size
  have ub := incidence_raw (hist.snapshot m).sound H fs xs
  have lb := pending_idle hist p fixed span m ok S
  dsimp only at ub lb
  omega

theorem pending_rate (hist : History I A lam fs s) (p : Pending I A H fs xs v u) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Claim I A H P) (m : d ∈ fs) (ok : OnTime A H d.before u ∨ 1 ≤ k)
    (alive : v ∈ xs) (S : Region V) :
    period d.before d.move.1 (fun D => Path.count D (real I H fs xs)) +
      2*period d.before d.move.1 (onChain S v) +
      2*period d.before d.move.1 (amount P) ≤
      2*period d.before d.move.1 (met (members xs)) + (k : Rat)*d.move.1 := by
  have kept : ∀ e ∈ real I H fs xs, members xs e.1 ∧ members xs e.2 :=
    fun e me => ⟨(real_edges e me).1,(real_edges e me).2.1⟩
  have miss (r : V) (no : ¬ hits (members xs) (d.before.cell r)) :
      amount P (d.before.cell r) = 0 := by
    apply if_neg
    intro paid
    obtain ⟨u,used,mem⟩ := paths.touched paid
    exact no ⟨u,p.used used,mem⟩
  rw [degree_rate _ _ _ _ kept,chain_rate (hist.snapshot m).sound _ (F := members xs) alive,met_rate,period_groups _ _ (members xs) _ miss]
  have ub := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (pending_degree hist p fixed span paths m ok S)) (hist.snapshot m).delay
  simp only [keep,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  have eq := congrArg (fun a : Rat => a * d.move.1)
    (count_paid P (groups d.before (members xs) true))
  dsimp only at eq
  rw [Rat.add_mul] at eq
  grind

end
end Joint

end Restricted

end Orienteering.Growth.Completion
