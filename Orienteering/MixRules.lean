import Orienteering.MixPrice

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}


def masks (I : Instance V) (A : V → Bool) (H : Pairs V) (l r : Rat) :=
  (jointRules I A l r).filter fun p => !(H.any fun e => p e.1 || p e.2)

def levels (I : Instance V) (A : V → Bool) (l : Rat) (f : Wood V) :=
  Wood.layerList I (Wood.through f (run I A l).periods (run I A l).last)

def removable (I : Instance V) (A : V → Bool) (H : Pairs V) (l r : Rat) (D : Region V) :=
  pieces (run I A l).periods (run I A r).periods (shared I A l r) D ∧ ¬ hits (onPath H) D

theorem Grid.keep (a : Grid I A x l r η limit m js) (p : Window I A H l r η k f)
    (D : Region V) (j : shared I A l r D) (cl : Closed H D) :
    Connected f.graph full D :=
  holds a.sides.1 a.sides.2.1 p j cl

theorem Grid.layer (a : Grid I A x l r η limit m js) (p : Window I A H l r η k f)
    (D : Region V) (j : shared I A l r D) (cl : Closed H D) :
    Wood.Layer I (Wood.through f (run I A l).periods (run I A l).last) D :=
  Wood.through_block (record I A a.sides.1).1 j.1 (a.keep p D j cl)

def Grid.hierarchy (a : Grid I A x l r η limit m js) (p : Window I A H l r η k f) :
    Hierarchy V where
  block := Wood.Layer I (Wood.through f (run I A l).periods (run I A l).last)
  rule := removable I A H l r
  member := fun rule => a.layer p _ (piece_member rule.1) (Closed.outside rule.2)
  nested := Wood.layer_nested
  refine := Wood.layer_binary

theorem Grid.rules (a : Grid I A x l r η limit m js) (p : Window I A H l r η k f) :
    Wood.Lists (a.hierarchy p) (levels I A l f) (masks I A H l r) := by
  refine ⟨Wood.layer_spec I _,?_⟩
  intro D
  have common := common_other (record I A a.sides.1).1 (record I A a.sides.2.2).1 D
  change pieces (run I A l).periods (run I A r).periods (shared I A l r) D ↔
    ∃ p ∈ jointRules I A l r, D = accepts p at common
  change removable I A H l r D ↔ _
  rw [removable,common]
  constructor
  · rintro ⟨⟨q,m,rfl⟩,out⟩
    exact ⟨q,List.mem_filter.mpr ⟨m,(avoids _ _).mpr out⟩,rfl⟩
  rintro ⟨q,m,rfl⟩
  obtain ⟨n,no⟩ := List.mem_filter.mp m
  exact ⟨⟨q,n,rfl⟩,(avoids _ _).mp no⟩

theorem Grid.safe (a : Grid I A x l r η limit m js) (p : Window I A H l r η k f)
    (fixed : A v = true) : Safe (a.hierarchy p) v :=
  fun _ e => piece_safe (record I A a.sides.1).1 (record I A a.sides.2.2).1 fixed e.1

theorem Grid.used (a : Grid I A x l r η limit m js) (p : Window I A H l r η k f)
    (on : onPath H v) : Safe (a.hierarchy p) v :=
  fun _ rule d => rule.2 ⟨v,on,d⟩

theorem Grid.compatible (a : Grid I A x l r η limit m js) (p : Window I A H l r η k f)
    (j : shared I A l r B) (cl : Closed H B) :
    Compatible (a.hierarchy p) f.graph B :=
  Wood.restricted (a.layer p B j cl) (fun _ d =>
    Wood.layer_connected (I := I) (Wood.through_subset f (run I A l).periods (run I A l).last) d)


end Mix

end Orienteering.Growth.Completion
