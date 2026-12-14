import Orienteering.MarkedBridge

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


def larger (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (p : V → Bool) :=
  (finish I H fs).survivors (Wood.exceptFor I (rules H fs) p) I.vertices

def sequence (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (s : State V) (p : V → Bool) :=
  Wood.restore I (finish I H fs) (blockList I fs s) (rules H fs) I.vertices p

def Plan.menu (b : Plan V) (I : Instance V) (fs : List (Frame V)) (s : State V) (p : V → Bool) :=
  b.entries I fs (larger I b.H fs p) (sequence I b.H fs s p)

theorem menu_size (hist : History I A lam fs s) (fixed : A b.x = true)
    (span : ∀ u, s.rep u = s.rep b.x) (p : V → Bool) :
    (b.menu I fs s p).length ≤ I.vertices.length := by
  have ord := (rule_step hist b.H fixed span p).2
  rw [Plan.menu,(b.entries_size ..).1]
  exact ord.length I

omit [DecidableEq V] in
theorem guarded_allocation {X : Region V} (T : Hierarchy V) (H : Pairs V)
    (alloc : Allocation I T X rows μ err) :
    Allocation I (guarded T H) X rows μ err :=
  ⟨alloc.error,alloc.owner,alloc.cap,fun _ a => alloc.rule a.1⟩

theorem rule_bridge (hist : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (suit : Suitable I A b β W L R) (span : ∀ u, s.rep u = s.rep b.x)
    (paths : Anchored I A b.H anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : b.menu I fs s p ⊆ slot.menu) :
    Bridge slot (4*lam) (extra b I fs rows zs anchors W L R 0)
      (value I (keep I b.H fs)) (value I (larger I b.H fs p)) := by
  obtain ⟨cut,ord⟩ := rule_step hist b.H suit.fixed span p
  have alloc := guarded_allocation _ b.H (l.allocation hist (X := vertices b.x b.y zs) incl)
  rw [Strip.same_value]
  exact bridge hist l suit span paths alloc cut ord
    (fun _ _ m => (during hist b.H span cut ord m).1) target base items

/-- A single computed menu serves all intermediate quotas, including
those strictly inside a jump caused by one high-reward vertex. -/
theorem rule_quota (I : Instance V) (pos : 0 ≤ lam)
    (suit : Suitable I A b β W L R) (paths : Anchored I A b.H anchors)
    (l : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs) (p : V → Bool) :
    let fs := (run I A lam).periods
    let menu := b.menu I fs (run I A lam).last p
    menu.length ≤ I.vertices.length ∧
    ∀ r, value I (keep I b.H fs) < r → r ≤ value I (larger I b.H fs p) →
      ∃ e ∈ menu, r ≤ e.credit ∧ e.credit ≤ value I (e.emit ++ [b.y]) ∧
        e.cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
          4*lam*(r - reward I b.x b.y zs) + extra b I fs rows zs anchors W L R 0 := by
  let fs := (run I A lam).periods
  let s := (run I A lam).last
  let menu := b.menu I fs s p
  let empty : DP.Arc V := ⟨b.i,b.j,[],0,0,0⟩
  let slot : DP.Slot V := ⟨reward I b.x b.y zs,2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)),
    empty,empty,menu⟩
  have hist := (record I A pos).1
  have span := Growth.connected I pos suit.fixed
  refine ⟨menu_size hist suit.fixed span p,?_⟩
  intro r lo hi
  have k := rule_bridge (p := p) (slot := slot) hist l suit span paths incl rfl rfl (fun _ a => a)
  obtain ⟨e,mem,credit,ub⟩ := k.cross (by grind) lo hi
  exact ⟨e,mem,credit,((b.entries_size I fs (larger I b.H fs p)
    (sequence I b.H fs s p)).2 e mem).1,ub⟩

end Orienteering.Growth.Completion
