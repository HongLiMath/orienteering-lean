import Orienteering.RestrictedTerms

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

open Virtual
variable {H' : Pairs V} {vs' ls ms : List V} {δ : Rat}

variable {h : History I A lam fs s}


def peak (I : Instance V) (H H' : Pairs V) (fs : List (Frame V)) (ls : List V) :=
  (finish I H fs).survivors (rules H' fs) ls

def toward (b : Plan V) (I : Instance V) (fs : List (Frame V)) (s : State V) (xs : List V) :=
  let run := Wood.plan I (finish I b.H fs) (blockList I fs s) (rules b.H fs) xs
  b.entries I fs xs (run.take I.vertices.length)

def phases (b : Plan V) (I : Instance V) (fs : List (Frame V)) (s : State V) (xs : List V) (z : V) :=
  let f := finish I b.H fs
  let ps := rules b.H fs
  let one := Wood.plan I f (blockList I fs s) (Wood.protecting ps z) xs
  b.entries I fs xs (one.take I.vertices.length) ++ toward b I fs s (middle f ps xs z)

def change (b : Plan V) (H' : Pairs V) (I : Instance V) (fs : List (Frame V)) (s : State V)
    (ls : List V) :=
  let xs := peak I b.H H' fs ls
  toward b I fs s xs ++ I.vertices.flatMap (phases (reroute b H') I fs s xs)

theorem toward_size (b : Plan V) (I : Instance V) (fs : List (Frame V)) (s : State V) (xs : List V) :
    (toward b I fs s xs).length ≤ I.vertices.length ∧
    ∀ e ∈ toward b I fs s xs, e.credit ≤ value I (e.emit ++ [b.y]) := by
  dsimp only [toward]
  constructor
  · rw [(b.entries_size ..).1,List.length_take]
    exact Nat.min_le_left _ _
  exact fun e m => ((b.entries_size ..).2 e m).1

theorem change_size (b : Plan V) (H' : Pairs V) (I : Instance V) (fs : List (Frame V))
    (s : State V) (ls : List V) :
    (change b H' I fs s ls).length ≤ I.vertices.length + I.vertices.length * (2*I.vertices.length) ∧
    ∀ e ∈ change b H' I fs s ls, e.credit ≤ value I (e.emit ++ [b.y]) := by
  dsimp only [change]
  constructor
  · rw [List.length_append]
    apply Nat.add_le_add (toward_size ..).1
    apply flat_bound
    intro z _
    dsimp only [phases]
    rw [List.length_append,(Plan.entries_size ..).1,List.length_take,Nat.two_mul]
    exact Nat.add_le_add (Nat.min_le_left _ _) (toward_size ..).1
  intro e m
  rcases List.mem_append.mp m with a | a
  · exact (toward_size ..).2 e a
  obtain ⟨z,_,mem⟩ := List.mem_flatMap.mp a
  dsimp only [phases] at mem
  rcases List.mem_append.mp mem with m | m
  · exact ((Plan.entries_size ..).2 _ m).1
  exact (toward_size (reroute b H') I fs s _).2 _ m

variable (k : Terms h q t b ls zs anchors rows β W L R slot)
include k

theorem Terms.first (p : Insert I A b.H H' x y)
    (items : toward b I fs s (peak I b.H H' fs ls) ⊆ slot.menu) :
    value I (clip I b.H fs ls) ≤ value I (peak I b.H H' fs ls) ∧
    Bridge slot (4*lam) (bill b I fs rows zs anchors W L R 0 0 t)
      (value I (clip I b.H fs ls)) (value I (peak I b.H H' fs ls)) := by
  obtain ⟨a,stable⟩ := Wood.survivors_ok (finish I b.H fs) ls (describes h H')
  have trace {U F} (m : Blocks (guarded h.hierarchy H') (finish I b.H fs).graph U F) :
      Blocks (guarded h.hierarchy b.H) (finish I b.H fs).graph U F := by
    induction m with
    | stop => exact .stop _
    | cut r l _ ih => exact .cut ((p.rule_iff h _).mp r).1 l ih
  have tag : Marked (guarded h.hierarchy b.H) (finish I b.H fs).graph
      (members (peak I b.H H' fs ls)) y :=
    fun _ r l => Classical.byContradiction fun no => stable ((p.rule_iff h _).mpr ⟨r,no⟩) l
  have listed : Wood.Lists (guarded h.hierarchy b.H) (blockList I fs s) (rules b.H fs) :=
    ⟨(blockList_ok h).1,describes h b.H⟩
  have ord := peel_to I listed (x := b.x) (fun _ r => h.safe k.path.fixed r.1)
    (k.dom.fixed k.path.fixed) (tree h b.H k.span) (conn h k.dom k.cut.block)
    (compatible_at h k.dom k.cut.block k.span) (trace a) tag
  dsimp only [toward,peak] at items
  rw [List.take_of_length_le (ord.length I)] at items
  exact k.plain (trace a) ord items


end Restricted

end Orienteering.Growth.Completion
