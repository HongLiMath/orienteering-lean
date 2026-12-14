import Orienteering.VirtualPromotion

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


def both (b : Plan V) (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (s : State V) (z : V) :=
  let f := finish I b.H fs
  let bs := blockList I fs s
  let ps := rules b.H fs
  let xs := promoted I H b.H fs
  let ys := middle f ps xs z
  b.entries I fs xs ((Wood.plan I f bs (Wood.protecting ps z) xs).take I.vertices.length) ++
    b.entries I fs ys ((Wood.plan I f bs ps ys).take I.vertices.length)

/-- The proof locates the deleted edge. The program can simply try
all possible endpoints, with at most two deletion orders per endpoint. -/
def after (b : Plan V) (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (s : State V) :=
  I.vertices.flatMap (both b I H fs s)

theorem after_size (b : Plan V) (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (s : State V) :
    (after b I H fs s).length ≤ I.vertices.length * (2*I.vertices.length) ∧
    ∀ e ∈ after b I H fs s, e.credit ≤ value I (e.emit ++ [b.y]) := by
  constructor
  · apply flat_bound
    intro z _
    unfold both
    rw [List.length_append,(b.entries_size ..).1,(b.entries_size ..).1,List.length_take,List.length_take]
    omega
  intro e m
  obtain ⟨z,_,mem⟩ := List.mem_flatMap.mp m
  unfold both at mem
  rcases List.mem_append.mp mem with a | a
  · exact ((b.entries_size _ _ _ _).2 _ a).1
  exact ((b.entries_size _ _ _ _).2 _ a).1

theorem after_bridge (hist : History I A lam fs s)
    (l : Ledger I A lam fs s rows) (pos : 0 ≤ t)
    (suit : Suitable I A b β W L R) (span : ∀ u, s.rep u = s.rep b.x)
    (paths : Anchored I A b.H anchors) (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (loss : Lost (guarded hist.hierarchy b.H) (finish I H fs).graph (finish I b.H fs).graph u v)
    (early : Deadline A b.H fs v t)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : after b I H fs s ⊆ slot.menu) :
    Bridge slot (4*lam) (extra b I fs rows zs anchors W L R 0 + 2*t)
      (value I (keep I b.H fs)) (value I (promoted I H b.H fs)) := by
  have lists : Wood.Lists (guarded hist.hierarchy b.H) (blockList I fs s) (rules b.H fs) :=
    ⟨(blockList_ok hist).1,describes hist b.H⟩
  have safe : Safe (guarded hist.hierarchy b.H) b.x := fun _ r => hist.safe suit.fixed r.1
  obtain ⟨cut,done⟩ := promoted_spec hist H b.H
  obtain ⟨z,choice,tr,one,second,two⟩ := two_steps I lists safe
    (tree hist b.H span) (compatible hist b.H) loss cut done
  have earlyZ : Deadline A b.H fs z t := by
    rcases choice with rfl | rfl
    · exact early
    exact ⟨[],fs,rfl,pos,fun _ _ => ⟨_,.inl suit.fixed,rfl⟩⟩
  have available : both b I H fs s z ⊆ slot.menu :=
    fun _ m => items (List.mem_flatMap.mpr ⟨z,I.complete z,m⟩)
  dsimp only [both] at available
  rw [List.take_of_length_le (one.length I),List.take_of_length_le (two.length I)] at available
  have alloc := guarded_allocation _ b.H (l.allocation hist (X := vertices b.x b.y zs) incl)
  have a := pending_bridge hist l suit span paths earlyZ (protected_allocation alloc z) tr one
    (fun _ _ m => pending hist span tr one second m)
    target base (fun _ m => available (List.mem_append.mpr (.inl m)))
  have c := bridge hist l suit span paths alloc second two
    (fun _ _ m => (during hist b.H span second two m).1)
    target base (fun _ m => available (List.mem_append.mpr (.inr m)))
  rw [Strip.same_value] at c
  rw [Strip.same_value]
  exact join_bridges (raise c (by grind)) a


end Virtual

end Orienteering.Growth.Completion
