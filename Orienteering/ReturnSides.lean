import Orienteering.ReturnPair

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

variable (a₀ : Pair I A b l r η limit t m js us ws anchors zs β W L R)


noncomputable def sideBill (I : Instance V) (A : V → Bool) (b : Plan V) (lam η t : Rat)
    (us : V → List (Atom V)) (anchors zs : List V) (W : Rat) (L R : Discount.Gap.Slot V → Rat) :=
  bill b I (run I A lam).periods us zs anchors W L R (Param.charge I.vertices.length η)
    (2*error I.vertices.length η) t

def commonScore (I : Instance V) (A : V → Bool) (b : Plan V) (l r lam : Rat) (rs : List V) :=
  Mix.score I A b l r rs (finish I b.H (run I A lam).periods)

include a₀ in
theorem Pair.start (left : minimalAt I A b l t zs xs) (d : commonAt I A b l r t zs rs)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : expansions I b (run I A l).periods (run I A l).last ⊆ slot.menu) :
    Bridge slot (4*l) (sideBill I A b l η t us anchors zs W L R)
      (ordinaryAt I A b l xs) (commonScore I A b l r l rs) := by
  have a := a₀.leftRules
  have c := a₀.left d
  have h := a₀.setup d
  have start := domain left.sub a₀.merged a₀.paths
  have k : Inside b (run I A l).periods (run I A l).last zs (members rs) (members rs) :=
    ⟨d.block.1,fun _ m => d.sub (.inl m),h.covered,fun _ m => m⟩
  have go := a.expand c left.block (fun _ m => left.sub (.inl m)) start.used k target base items
  have low := (matching a.hist a₀.rightRules.hist a₀.grid.fixed c.span d.block.1 h.root h.covered
    (common_other a.hist a₀.rightRules.hist)).1
  exact go.append (.decrease low (.stop _))

include a₀ in
theorem Pair.stop (right : minimalAt I A b r t zs ys) (d : commonAt I A b l r t zs rs)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : release I b (run I A r).periods (run I A r).last rs (jointRules I A l r) ⊆ slot.menu)
    (tail : expansions I b (run I A r).periods (run I A r).last ⊆ slot.menu) :
    Bridge slot (4*l) (sideBill I A b r η t ws anchors zs W L R)
      (commonScore I A b l r r rs) (ordinaryAt I A b r ys) := by
  have a := a₀.rightRules
  have c := a₀.right d
  have h := a₀.setup d
  have k : Inside b (run I A r).periods (run I A r).last zs (members rs) (members rs) :=
    ⟨d.block.2,fun _ m => d.sub (.inl m),h.covered,fun _ m => m⟩
  have high := (matching a.hist a₀.leftRules.hist a₀.grid.fixed c.span d.block.2 h.root h.covered
    (commonRules_ok a.hist a₀.leftRules.hist)).2
  have eq : commonScore I A b l r r rs = score I b.H (run I A r).periods rs (jointRules I A l r) := high
  rw [eq]
  have first := a.release_all c k target base items
  have endpt := a₀.last right
  have used := (domain right.sub endpt.merged a₀.paths).used
  have last : Inside b (run I A r).periods (run I A r).last zs (members ys) (members ys) :=
    ⟨right.block,fun _ m => right.sub (.inl m),used,fun _ m => m⟩
  have small := a.restrict (qs := []) (by simp)
  exact first.append (small.expand endpt d.block.2 k.holds h.covered last target base tail)


end Return

end Restricted

end Orienteering.Growth.Completion
