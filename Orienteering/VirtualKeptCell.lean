import Orienteering.BandContactSuccess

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

namespace Virtual
variable {H' : Pairs V} {u : V} {X : Region V} {c δ δ' a d e : Rat}


variable {P B : Region V} {d₀ : Frame V}

theorem marked_retained (h : History I A lam fs s)
    (span : ∀ v, s.rep v = s.rep x)
    (tr : Blocks (guarded h.hierarchy H) (finish I H fs).graph full U)
    (tag : Marked (guarded h.hierarchy H) (finish I H fs).graph U y)
    (tail : Blocks (guarded h.hierarchy H) (finish I H fs).graph U F)
    (m : d₀ ∈ fs) (base : F z)
    (eq : d₀.before.rep y = d₀.before.rep z) :
    ∀ v, U v → ¬ F v → d₀.before.rep v = d₀.before.rep z := by
  let T := protect (guarded h.hierarchy H) z
  have safe : Safe T z := fun _ r => r.2
  have marked : Marked T (finish I H fs).graph U y := fun _ r => tag r.1
  have whole := tree h H span
  have live : Live T (finish I H fs).graph U :=
    ⟨whole.acyclic.restrict tr.sub,tr.connected whole.spanning,
      fun r b s => tr.connected (compatible h H r.1 b s),marked.chain⟩
  obtain ⟨w,k⟩ := stage h H m
  have cell : T.block (d₀.before.cell z) := .inl ⟨d₀,m,z,rfl⟩
  apply confined (retain tail base) live safe (tail.sub base) marked cell rfl eq
    (P:=w.part z) (fun _ b => k.cell b) (tr.connected (k.conn z))
  intro D i j rule di bi pj edge dj
  have ne : (seed I H).name i ≠ (seed I H).name j := by
    intro same
    exact rule.1.2 ⟨i,incident same (by rintro rfl; contradiction),di⟩
  have equal : d₀.before.rep i = d₀.before.rep j := by
    apply Classical.byContradiction
    intro split
    exact k.sep edge ne split ((k.cell bi).trans (Eq.symm pj))
  exact equal.symm.trans bi

/-- Once the inserted vertex and a retained vertex share a cell, every vertex
exposed by that insertion is in the very same cell. -/
theorem Insert.retained_locality (move : Insert I A H H' u y)
    (h : History I A lam fs s) (root : A x) (span : ∀ v, s.rep v = s.rep x)
    (m : d₀ ∈ fs) (base : z ∈ keep I H fs)
    (eq : d₀.before.rep y = d₀.before.rep z) :
    ∀ v ∈ promoted I H H' fs, v ∉ keep I H fs → d₀.before.rep v = d₀.before.rep z := by
  let K := promoted I H H' fs
  let T := guarded h.hierarchy H
  have safe : Safe T x := fun _ r => h.safe root r.1
  have tr := (move.promote h root span).1
  have tag : Marked T (finish I H fs).graph (members K) y :=
    fun _ rule leaf => Classical.byContradiction fun no =>
      (promoted_spec h H H').2 ((move.rule_iff h _).mpr ⟨rule,no⟩) leaf
  obtain ⟨tail,done⟩ := Wood.survivors_ok (finish I H fs) K (describes h H)
  have old := pruned h H
  have id := old.cuts.unique (Wood.follow tr tail) (tree h H span).spanning trivial safe old.stable done
  rw [← id] at tail
  exact marked_retained h span tr tag tail m base eq

end Virtual
end Orienteering.Growth.Completion
