import Orienteering.ReturnTable
import Orienteering.CutPair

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


abbrev region (I : Instance V) (A : V → Bool) (b : Plan V) (lam t : Rat) (zs : List V) :=
  enlarge A (sample I A lam t) (vertices b.x b.y zs)

abbrev minimalAt (I : Instance V) (A : V → Bool) (b : Plan V) (lam t : Rat)
    (zs xs : List V) :=
  minimal I A lam (region I A b lam t zs) xs

abbrev commonAt (I : Instance V) (A : V → Bool) (b : Plan V) (l r t : Rat)
    (zs rs : List V) :=
  Truncation (Mix.shared I A l r) (region I A b l t zs) (members rs)

def ordinaryAt (I : Instance V) (A : V → Bool) (b : Plan V) (lam : Rat) (xs : List V) :=
  value I (clip I b.H (run I A lam).periods xs)

structure Pair (I : Instance V) (A : V → Bool) (b : Plan V) (l r η limit t : Rat)
    (m : Nat) (js : List Job) (us ws : V → List (Atom V)) (anchors zs : List V)
    (β W : Rat) (L R : Discount.Gap.Slot V → Rat) : Prop where
  grid : Mix.Grid I A b.x l r η limit m js
  lo : Ledger I A l (run I A l).periods (run I A l).last us
  hi : Ledger I A r (run I A r).periods (run I A r).last ws
  pos : 0 ≤ t
  merged : Merged (sample I A l t) b.H
  paths : Anchored I A b.H anchors
  suit : Priced I A b β W L R
  incl : ∀ z, A z = true → z ∈ route b.x b.y zs

variable (a₀ : Pair I A b l r η limit t m js us ws anchors zs β W L R)


include a₀ in
theorem Pair.leftRules :
    Allowed I A l l (Param.charge I.vertices.length η) (run I A l).periods
      (run I A l).last us (vertices b.x b.y zs) [] := by
  have g := a₀.grid
  have v := neighbors_at g.here g.pair g.fixed g.mesh g.cover g.diam a₀.lo a₀.hi
  exact allowed v.leftAdd a₀.incl

include a₀ in
theorem Pair.rightRules :
    Allowed I A r l (Param.charge I.vertices.length η) (run I A r).periods
      (run I A r).last ws (vertices b.x b.y zs) (jointRules I A l r) := by
  have g := a₀.grid
  exact allowed (at_grid g.here g.pair g.fixed g.mesh g.cover g.diam a₀.hi) a₀.incl

include a₀ in
theorem Pair.left (d : commonAt I A b l r t zs rs) :
    Context I A b (run I A l).periods (run I A l).last (sample I A l t) (Mix.shared I A l r)
      (members rs) t (2*error I.vertices.length η) anchors zs β W L R :=
  ⟨Growth.connected I a₀.grid.sides.1 a₀.grid.fixed,a₀.incl,a₀.paths,a₀.suit,
    clock I A a₀.grid.sides.1 a₀.pos,a₀.merged,d,a₀.grid.loss.1⟩

include a₀ in
theorem Pair.right (d : commonAt I A b l r t zs rs) :
    Context I A b (run I A r).periods (run I A r).last (sample I A l t) (Mix.shared I A l r)
      (members rs) t (2*error I.vertices.length η) anchors zs β W L R := by
  have hi := a₀.grid.sides.2.2
  refine ⟨Growth.connected I hi a₀.grid.fixed,a₀.incl,a₀.paths,a₀.suit,?_,a₀.merged,d,a₀.grid.loss.2⟩
  obtain ⟨pre,post,eq,le,h⟩ := clock I A hi a₀.pos
  exact ⟨pre,post,eq,le,fun d m _ _ same => h d m (a₀.grid.samples a₀.pos same)⟩

include a₀ in
theorem Pair.last (d : minimalAt I A b r t zs ys) :
    Context I A b (run I A r).periods (run I A r).last (sample I A r t)
      (Block (run I A r).periods (run I A r).last) (members ys)
      t (2*error I.vertices.length η) anchors zs β W L R := by
  have hi := a₀.grid.sides.2.2
  refine ⟨Growth.connected I hi a₀.grid.fixed,a₀.incl,a₀.paths,a₀.suit,
    clock I A hi a₀.pos,Mix.Merged.later (a₀.grid.samples a₀.pos) a₀.merged,d,?_⟩
  rw [missing_total a₀.hi (fun _ hit k => k.1 hit)]
  exact Rat.mul_nonneg (by decide) (error_pos _ a₀.grid.mesh)

include a₀ in
theorem Pair.setup (d : commonAt I A b l r t zs rs) :
    Mix.Setup I A b l r η limit t m js us anchors zs (region I A b l t zs) (members rs) β W L R :=
  ⟨a₀.grid,a₀.lo,a₀.paths,a₀.suit,a₀.incl,a₀.pos,a₀.merged,fun _ m => m,fun _ m => .inl m,
    (domain d.sub a₀.merged a₀.paths).used,d⟩


end Return

end Restricted

end Orienteering.Growth.Completion
