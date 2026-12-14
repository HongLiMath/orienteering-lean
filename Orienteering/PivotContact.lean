import Orienteering.PivotRetained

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


/-- A cell meeting the pruned tree incurs no deletion charge, even
when the vertex of contact is neither permanent nor on a virtual path. -/
def touches (K : List V) (s : State V) (v : V) :=
  ∃ z ∈ K, s.rep z = s.rep v

def units (K : List V) (s : State V) (v : V) : Nat :=
  if touches K s v then 0 else if s.active v then 2 else 1

/-- A removable leaf meeting the old tree would restrict to a
removable leaf there, contrary to stability. -/
theorem excludes (hist : History I A lam fs s)
    (fixed : A x) (span : ∀ u, s.rep u = s.rep x)
    (sub : keep I H fs ⊆ xs) (r : Rule fs D) (nu : ¬ hits (onPath H) D)
    (leaf : Leaf (finish I H fs).graph (members xs) D) (hz : z ∈ keep I H fs) : ¬ D z := by
  intro dz
  have old := pruned hist H
  have conn := old.cuts.connected (tree hist H span).spanning
  obtain ⟨i,j,cut,_,_⟩ := conn D z x hz trivial (old.fixed fixed) trivial dz (hist.safe fixed r)
  obtain ⟨p,q,_,uniq⟩ := leaf
  apply old.stable (D:=D) ⟨r,nu⟩
  refine ⟨i,j,cut,?_⟩
  have eq := uniq i j ⟨sub cut.1,sub cut.2.1,cut.2.2⟩
  intro a b c
  have rest := uniq a b ⟨sub c.1,sub c.2.1,c.2.2⟩
  exact ⟨rest.1.trans eq.1.symm,rest.2.trans eq.2.symm⟩

theorem idle_le (hist : History I A lam fs s) (p : During I A H fs xs v)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x) (m : d ∈ fs) (sub : keep I H fs ⊆ xs) (away : ∀ w ∈ keep I H fs, ¬ S w) :
    let ac := groups d.before (members xs) true
    let cold := idle d.before H (members xs)
    2*cold.length + 2*chainUnit ac v S ≤ mass (crossing d.before (real I H fs xs)) cold +
      units (keep I H fs) d.before v := by
  let ac := groups d.before (members xs) true
  let cold := idle d.before H (members xs)
  let es := crossing d.before (real I H fs xs)
  by_cases hit : touches (keep I H fs) d.before v
  · rw [units,if_pos hit]
    obtain ⟨z,hz,eq⟩ := hit
    have no : chainUnit ac v S = 0 := by
      apply if_neg
      rintro ⟨D,mem,dv,sb⟩
      obtain ⟨r,_,_,_,rfl⟩ := in_groups.mp mem
      exact away z hz (sb (eq.trans dv))
    have lb : 2*cold.length ≤ mass es cold := by
      apply twice
      intro D md
      obtain ⟨inG,nu⟩ := List.mem_filter.mp md
      obtain ⟨r,_,met,off,rfl⟩ := in_groups.mp inG
      have rule := (hist.snapshot m).cold r (by simp at off; exact off)
      have unused := of_decide_eq_true nu
      have conn := p.pres _ (tree hist H span).spanning
      have b := real_boundary (H:=H) (I:=I) (fs:=fs) conn (p.pins fixed)
        (hist.safe fixed rule) met unused
      apply Nat.le_of_not_lt
      intro low
      have dv := p.mark rule unused (b.only low)
      exact excludes hist fixed span sub rule unused (b.only low) hz (eq.trans dv)
    dsimp only [ac,cold,es] at no lb ⊢
    omega
  have ne : d.before.rep x ≠ d.before.rep v := fun eq => hit ⟨x,(pruned hist H).fixed fixed,eq⟩
  have old := local_idle hist p fixed span m (away x ((pruned hist H).fixed fixed))
  rw [edgeUnits,if_neg ne] at old
  rw [units,if_neg hit]
  exact old

end Contact
end Pivot
end
end Orienteering.Growth.Completion
