import Orienteering.MixQuota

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

namespace Return
open Virtual Addition
variable {l r limit η τ : Rat} {K : Region V} {qs : List (V → Bool)}
  {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V}


/-- The auxiliary masks are either a sibling to be attached or
temporary rules certified at the other multiplier. -/
structure Allowed (I : Instance V) (A : V → Bool) (lam μ err : Rat)
    (fs : List (Frame V)) (s : State V) (us : V → List (Atom V))
    (X : Region V) (ps : List (V → Bool)) : Prop where
  hist : History I A lam fs s
  ledger : Ledger I A lam fs s us
  member : ∀ ⦃D⦄, Masks fs ps D → Block fs s D
  safe : ∀ ⦃D⦄, Masks fs ps D → ∀ ⦃v⦄, A v = true → ¬ D v
  alloc : Allocation I (changeRules hist.hierarchy (Masks fs ps) member) X us μ err

theorem allowed (a : Addition I A μ lam η fs s us ps) (incl : ∀ v, A v = true → X v) :
    Allowed I A lam μ (Param.charge I.vertices.length η) fs s us X ps :=
  ⟨a.history,a.ledger,fun _ r => a.member r,fun _ r _ k => a.safe k r,a.allocation incl⟩

theorem Allowed.restrict (a : Allowed I A lam μ err fs s us X ps) (sub : qs ⊆ ps) :
    Allowed I A lam μ err fs s us X qs := by
  have le : ∀ ⦃D⦄, Masks fs qs D → Masks fs ps D := by
    rintro D (d | ⟨p,m,rfl⟩)
    · exact .inl d
    exact .inr ⟨p,sub m,rfl⟩
  exact ⟨a.hist,a.ledger,fun _ d => a.member (le d),fun _ d => a.safe (le d),
    a.alloc.error,a.alloc.owner,a.alloc.cap,fun _ d => a.alloc.rule (le d)⟩

theorem Allowed.sibling (a : Allowed I A lam μ err fs s us X [])
    (incl : ∀ z, A z = true → X z) (fixed : A x = true) (sub : Prune.Sub X D)
    (t : Sibling (Block fs s) C D (accepts p)) :
    Allowed I A lam μ err fs s us X [p] := by
  have ok : ∀ ⦃J⦄, Masks fs [p] J → Block fs s J := by
    rintro J (old | ⟨w,m,rfl⟩)
    · exact a.hist.hierarchy.member old
    rw [List.eq_of_mem_singleton m]
    exact t.extra
  refine ⟨a.hist,a.ledger,ok,?_,a.alloc.error,a.alloc.owner,a.alloc.cap,?_⟩
  · rintro J (old | ⟨w,m,rfl⟩) z perm
    · exact a.hist.safe perm old
    rw [List.eq_of_mem_singleton m]
    exact t.dis (sub (incl z perm))
  rintro J (old | ⟨w,m,rfl⟩)
  · exact a.alloc.rule (Or.inl old)
  rw [List.eq_of_mem_singleton m]
  right
  refine ⟨fun _ d xz => t.dis (sub xz) d,?_⟩
  intro z dz d md no
  obtain ⟨r,rz⟩ := a.ledger.valid z d md
  have hit := Sibling.ancestor (T := a.hist.hierarchy) t dz r rz no
  exact ⟨x,incl x fixed,hit (sub (incl x fixed))⟩

def Allowed.hierarchy (a : Allowed I A lam μ err fs s us X ps) (H : Pairs V) : Hierarchy V :=
  guarded (changeRules a.hist.hierarchy (Masks fs ps) a.member) H

def masks (H : Pairs V) (fs : List (Frame V)) (ps : List (V → Bool)) :=
  (candidates fs ++ ps).filter fun p => !(H.any fun e => p e.1 || p e.2)

theorem Allowed.lists (a : Allowed I A lam μ err fs s us X ps) (H : Pairs V) :
    Wood.Lists (a.hierarchy H) (blockList I fs s) (masks H fs ps) := by
  refine ⟨(blockList_ok a.hist).1,?_⟩
  intro D
  have old : Masks fs ps D ↔ ∃ p ∈ candidates fs ++ ps, D = accepts p := by
    rw [Masks,rules_iff]
    simp only [List.mem_append]
    grind
  change Masks fs ps D ∧ ¬ hits (onPath H) D ↔ _
  rw [old]
  constructor
  · rintro ⟨⟨p,m,rfl⟩,out⟩
    exact ⟨p,List.mem_filter.mpr ⟨m,(avoids _ _).mpr out⟩,rfl⟩
  rintro ⟨p,m,rfl⟩
  obtain ⟨mem,o⟩ := List.mem_filter.mp m
  exact ⟨⟨p,mem,rfl⟩,(avoids _ _).mp o⟩

theorem Allowed.fixed (a : Allowed I A lam μ err fs s us X ps) (H : Pairs V)
    (m : A x = true) : Safe (a.hierarchy H) x := fun _ r => a.safe r.1 m

theorem Allowed.used (a : Allowed I A lam μ err fs s us X ps)
    (m : onPath H v) : Safe (a.hierarchy H) v := fun _ r d => r.2 ⟨v,m,d⟩

theorem Allowed.allocation (a : Allowed I A lam μ err fs s us X ps) (H : Pairs V) :
    Allocation I (a.hierarchy H) X us μ err :=
  ⟨a.alloc.error,a.alloc.owner,a.alloc.cap,fun _ r => a.alloc.rule r.1⟩


end Return

end Restricted

end Orienteering.Growth.Completion
