import Orienteering.ReturnBound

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

variable (a₀ : Allowed I A lam μ err fs s us (vertices b.x b.y zs) ps)
  (c₀ : Context I A b fs s q J B t ε anchors zs β W L R)


def score (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (xs : List V)
    (ps : List (V → Bool)) := Wood.localScore I (finish I H fs) (masks H fs ps) xs

def bigger (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (xs : List V)
    (ps : List (V → Bool)) (p : V → Bool) :=
  Wood.survivors (finish I H fs) (Wood.exceptFor I (masks H fs ps) p) xs

def order (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (s : State V) (xs : List V)
    (ps : List (V → Bool)) (p : V → Bool) :=
  Wood.restore I (finish I H fs) (blockList I fs s) (masks H fs ps) xs p

def removeOne (I : Instance V) (b : Plan V) (fs : List (Frame V)) (s : State V)
    (xs : List V) (ps : List (V → Bool)) (p : V → Bool) :=
  (b.entries I fs (bigger I b.H fs xs ps p) (order I b.H fs s xs ps p)).take I.vertices.length

include a₀ c₀ in
theorem Allowed.one (k : Inside b fs s zs B (members xs)) (p : V → Bool)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : removeOne I b fs s xs ps p ⊆ slot.menu) :
    Bridge slot (4*μ) (bill b I fs us zs anchors W L R err ε t)
      (score I b.H fs xs ps) (value I (bigger I b.H fs xs ps p)) := by
  let f := finish I b.H fs
  let ys := bigger I b.H fs xs ps p
  let vs := order I b.H fs s xs ps p
  have list := a₀.lists b.H
  have safe := a₀.fixed b.H c₀.suit.fixed
  have whole := contains a₀.hist k.block k.used
  have c := Wood.induced_conn whole
  have tree := Completion.tree a₀.hist b.H c₀.span
  have trace : Blocks (a₀.hierarchy b.H) f.graph (members xs) (members ys) :=
    (Wood.survivors_ok f xs (list.exceptFor I p).2).1.extend (.stop _)
  have small := (Wood.survivors_ok f xs list.2).1
  have ord := Wood.rule_order (f := f) I list p safe k.root
    (tree.acyclic.restrict (fun _ _ => trivial)) c (a₀.compatible c₀ k)
  have size : (b.entries I fs ys vs).length ≤ I.vertices.length :=
    Nat.le_trans (Nat.le_of_eq (b.entries_size I fs ys vs).1) (ord.length I)
  have menu : b.entries I fs ys vs ⊆ slot.menu := by
    rw [← List.take_of_length_le size]; exact items
  rw [score,Wood.localScore_eq,Strip.same_value]
  apply trace_bridge ord.trace
  rintro ⟨F,v⟩ mem
  obtain ⟨_,sub,S,pt⟩ := ord.stage (f := f) (trace.connected c) mem
  have found := mem
  rw [← Wood.views_eq] at found
  obtain ⟨⟨ls,w⟩,m,eq⟩ := List.mem_map.mp found
  cases eq
  have mid : Pending I A b.H fs ls w b.x := by
    refine ⟨fun _ a => sub (small.root (a₀.fixed b.H a) (k.holds (c₀.incl _ a))),
      fun _ o => sub (small.root (a₀.used o) (k.used o)),?_,
      fun _ r out leaf => .inl (pt.allMarks ⟨.inl r,out⟩ leaf)⟩
    intro D cd
    exact (Completion.preserve ord mem).2 D (trace.connected (intersection I tree whole cd))
  obtain ⟨credit,price⟩ := a₀.entry c₀ k trace mid pt
  refine ⟨b.entry I fs ls,menu (List.mem_map.mpr ⟨_,m,rfl⟩),by rw [credit]; exact Rat.le_refl,?_⟩
  rw [target,base]
  exact price


end Return

end Restricted

end Orienteering.Growth.Completion
