import Orienteering.VirtualBridge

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


def promoted (I : Instance V) (H H' : Pairs V) (fs : List (Frame V)) :=
  (finish I H fs).survivors (rules H' fs) I.vertices

theorem promoted_spec (h : History I A lam fs s) (H H' : Pairs V) :
    let K := members (promoted I H H' fs)
    Blocks (guarded h.hierarchy H') (finish I H fs).graph full K ∧
    Stable (guarded h.hierarchy H') (finish I H fs).graph K := by
  have m := Wood.survivors_ok (finish I H fs) I.vertices (describes h H')
  rw [members_all] at m
  exact m

theorem Insert.rule_iff (p : Insert I A H H' x y) (h : History I A lam fs s) (D : Region V) :
    (guarded h.hierarchy H').rule D ↔ (guarded h.hierarchy H).rule D ∧ ¬ D y := by
  change Rule fs D ∧ ¬ hits (onPath H') D ↔ (Rule fs D ∧ ¬ hits (onPath H) D) ∧ ¬ D y
  constructor
  · rintro ⟨r,no⟩
    have avoid (v) (d : D v) : ¬ ((A v = true ∨ onPath H v) ∨ v = y) :=
      fun m => ((p.pins v).mpr m).elim (fun a => h.safe a r d) (fun e => no ⟨v,e,d⟩)
    exact ⟨⟨r,fun ⟨w,m,d⟩ => avoid w d (.inl (.inr m))⟩,fun d => avoid y d (.inr rfl)⟩
  rintro ⟨⟨r,no⟩,ny⟩
  refine ⟨r,?_⟩
  rintro ⟨w,m,d⟩
  rcases (p.pins w).mp (.inr m) with (a | e) | rfl
  · exact h.safe a r d
  · exact no ⟨w,e,d⟩
  exact ny d

theorem Insert.promote (p : Insert I A H H' x y) (h : History I A lam fs s)
    (fixed : A z = true) (span : ∀ v, s.rep v = s.rep z) :
    let K := members (promoted I H H' fs)
    let f := finish I H fs
    let T := guarded h.hierarchy H
    Blocks T f.graph full K ∧ Wood.Order (Charged T f.graph f.graph K) K
      (members (keep I H fs)) (Wood.plan I f (blockList I fs s) (rules H fs) (promoted I H H' fs)) := by
  obtain ⟨a,stable⟩ := promoted_spec h H H'
  have trace {U F} (m : Blocks (guarded h.hierarchy H') (finish I H fs).graph U F) :
      Blocks (guarded h.hierarchy H) (finish I H fs).graph U F := by
    induction m with
    | stop => exact .stop _
    | cut r l _ ih => exact .cut ((p.rule_iff h _).mp r).1 l ih
  have tag : Marked (guarded h.hierarchy H) (finish I H fs).graph
      (members (promoted I H H' fs)) y :=
    fun _ r l => Classical.byContradiction fun no => stable ((p.rule_iff h _).mpr ⟨r,no⟩) l
  have listed : Wood.Lists (guarded h.hierarchy H) (blockList I fs s) (rules H fs) :=
    ⟨(blockList_ok h).1,describes h H⟩
  exact ⟨trace a,peel_from I listed (x := z) (fun _ r => h.safe fixed r.1) (tree h H span)
    (compatible h H) (trace a) tag⟩

def before (b : Plan V) (I : Instance V) (H' : Pairs V) (fs : List (Frame V)) (s : State V) :=
  let xs := promoted I b.H H' fs
  b.entries I fs xs (Wood.plan I (finish I b.H fs) (blockList I fs s) (rules b.H fs) xs)

theorem before_bridge (p : Insert I A b.H H' x y) (hist : History I A lam fs s)
    (l : Ledger I A lam fs s rows)
    (suit : Suitable I A b β W L R) (span : ∀ u, s.rep u = s.rep b.x)
    (paths : Anchored I A b.H anchors) (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : before b I H' fs s ⊆ slot.menu) :
    (before b I H' fs s).length ≤ I.vertices.length ∧
    Bridge slot (4*lam) (extra b I fs rows zs anchors W L R 0)
      (value I (keep I b.H fs)) (value I (promoted I b.H H' fs)) := by
  obtain ⟨cut,ord⟩ := p.promote hist suit.fixed span
  have alloc := guarded_allocation _ b.H (l.allocation hist (X := vertices b.x b.y zs) incl)
  constructor
  · unfold before
    rw [(b.entries_size ..).1]
    exact ord.length I
  rw [Strip.same_value]
  exact bridge hist l suit span paths alloc cut ord
    (fun _ _ m => (during hist b.H span cut ord m).1) target base items


end Virtual

end Orienteering.Growth.Completion
