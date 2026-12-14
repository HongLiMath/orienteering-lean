import Orienteering.VirtualLocate
import Orienteering.VirtualPeel
import Orienteering.Early

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Virtual
variable {b : Wood V} {H' ds qs : Pairs V} {e : V × V} {u : V}

open Classical
noncomputable section
variable {anchors : List V} {d : Frame V} {k : Nat} {pre post : List (Frame V)}

structure Pending (I : Instance V) (A : V → Bool) (H : Pairs V) (fs : List (Frame V))
    (xs : List V) (v u : V) : Prop where
  pins : ∀ ⦃u⦄, A u = true → u ∈ xs
  used : ∀ ⦃u⦄, onPath H u → u ∈ xs
  pres : ∀ D, Connected (finish I H fs).graph full D →
    Connected (finish I H fs).graph (members xs) D
  mark : ∀ ⦃D⦄, Rule fs D → ¬ hits (onPath H) D →
    Leaf (finish I H fs).graph (members xs) D → D v ∨ D u

theorem pending_idle (hist : History I A lam fs s) (p : Pending I A H fs xs v u)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x) (m : d ∈ fs)
    (ok : OnTime A H d.before u ∨ 1 ≤ k) (S : Region V) :
    let ac := groups d.before (members xs) true
    let cold := idle d.before H (members xs)
    2*cold.length + 2*chainUnit ac v S ≤ mass (crossing d.before (real I H fs xs)) cold + 2 + k := by
  let cold := idle d.before H (members xs)
  let es := crossing d.before (real I H fs xs)
  let G := (finish I H fs).graph
  have all (D) (md : D ∈ cold) :
      Boundary G (members xs) es D ∧ (Leaf G (members xs) D → D v ∨ D u) ∧ (OnTime A H d.before u → ¬ D u) := by
    obtain ⟨inG,no⟩ := List.mem_filter.mp md
    obtain ⟨r,_,met,off,rfl⟩ := in_groups.mp inG
    have rule := (hist.snapshot m).cold r (by simp at off; exact off)
    have unused := of_decide_eq_true no
    have conn := p.pres _ (tree hist H span).spanning
    refine ⟨real_boundary conn (p.pins fixed) (hist.safe fixed rule) met unused,p.mark rule unused,?_⟩
    rintro ⟨z,az,eq⟩ cu
    have cz : d.before.cell r z := eq.symm.trans cu
    exact az.elim (fun a => hist.safe a rule cz) (fun e => unused ⟨z,e,cz⟩)
  have sub : cold.Sublist (groups d.before (members xs) false) := List.filter_sublist
  have nd := List.nodup_append.mp (partition_nodup (F := members xs) (hist.snapshot m).sound)
  have apart := partition_apart d.before (members xs)
  have part : Apart cold := fun _ _ a b => apart
    (List.mem_append.mpr (.inr (sub.subset a))) (List.mem_append.mpr (.inr (sub.subset b)))
  dsimp only
  unfold chainUnit
  split
  · next on =>
    obtain ⟨B,mb,bv,_⟩ := on
    have only (D) (md : D ∈ cold) (m : Leaf G (members xs) D) : D u := by
      apply ((all D md).2.1 m).resolve_left
      intro dv
      exact apart (List.mem_append.mpr (.inl mb)) (List.mem_append.mpr (.inr (sub.subset md)))
        (nd.2.2 B mb D (sub.subset md)) bv dv
    rcases ok with early | one
    · have lb : 2*cold.length ≤ mass es cold := by
        apply twice
        exact fun D md => Nat.le_of_not_lt fun low =>
          (all D md).2.2 early (only D md ((all D md).1.only low))
      dsimp only [cold,es] at lb
      omega
    have lb := idle_mass (v := u) (nd.2.1.sublist sub) part
      (fun D md => (all D md).1) only
    dsimp only [cold,es] at lb
    omega
  have le := two_marks (v := v) (w := u) (nd.2.1.sublist sub) part
    (fun D md => (all D md).1) (fun D md => (all D md).2.1)
  dsimp only [cold,es] at le
  omega

theorem pending_degree (hist : History I A lam fs s) (p : Pending I A H fs xs v u)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x)
    (paths : Anchored I A H anchors) (m : d ∈ fs)
    (ok : OnTime A H d.before u ∨ 1 ≤ k) (S : Region V) :
    mass (crossing d.before (real I H fs xs)) (groups d.before (members xs) true) +
      2*chainUnit (groups d.before (members xs) true) v S ≤
      2 * (counted d.before H anchors (members xs)).length + k := by
  obtain ⟨w,r⟩ := stage hist H m
  have size := rank p.pres (p.pins fixed) r
    (representatives p.pins (hist.snapshot m).sound r paths)
  rw [List.length_map,List.length_append] at size
  have ub := incidence_raw (hist.snapshot m).sound H fs xs
  have lb := pending_idle hist p fixed span m ok S
  dsimp only at ub lb
  omega

theorem pending_rate (hist : History I A lam fs s) (p : Pending I A H fs xs v u) (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (paths : Anchored I A H anchors) (m : d ∈ fs) (ok : OnTime A H d.before u ∨ 1 ≤ k)
    (alive : v ∈ xs) (S : Region V) :
    period d.before d.move.1 (fun D => Path.count D (real I H fs xs)) +
      2*period d.before d.move.1 (onChain S v) +
      2*period d.before d.move.1 (unit H anchors) ≤
      2*period d.before d.move.1 (met (members xs)) + (k : Rat)*d.move.1 := by
  have kept : ∀ e ∈ real I H fs xs, members xs e.1 ∧ members xs e.2 :=
    fun e me => ⟨(real_edges e me).1,(real_edges e me).2.1⟩
  have miss (r : V) (no : ¬ hits (members xs) (d.before.cell r)) :
      unit H anchors (d.before.cell r) = 0 := by
    apply if_neg
    rintro ⟨⟨u,used,mem⟩,_⟩
    exact no ⟨u,p.used used,mem⟩
  rw [degree_rate _ _ _ _ kept,chain_rate (hist.snapshot m).sound _ (F := members xs) alive,met_rate,period_groups _ _ (members xs) _ miss]
  have ub := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (pending_degree hist p fixed span paths m ok S)) (hist.snapshot m).delay
  simp only [counted,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  have eq := congrArg (fun a : Rat => a * d.move.1)
    (remaining H anchors (groups d.before (members xs) true))
  dsimp only at eq
  rw [Rat.add_mul] at eq
  grind



end

end Virtual

end Orienteering.Growth.Completion
