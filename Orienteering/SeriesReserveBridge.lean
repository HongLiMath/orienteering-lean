import Orienteering.SeriesRoute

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

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)


def withLoops (I : Instance V) (A : V → Bool) (b : Plan V) (l r η limit : Rat) (m n p₀ : Nat)
    (d : Layout V) (oldLoops newLoops rings : List (Trip V)) :=
  options I A b l r η m rings (sequence I A b.x l r limit n p₀ d oldLoops newLoops)
    (endpoint I A r limit n p₀ d newLoops)

theorem transfer (g : Mix.Grid I A x l r η limit m js) (p : Rooted I A anchors H) :
    saving I (run I A r).periods anchors H - 8*Param.error I.vertices.length η ≤
    saving I (run I A l).periods anchors H := by
  have k := (endpoint_prices g.here g.pair g.fixed g.mesh
    (fun y => Rat.le_trans (g.diam y) g.cover) p.test).2
  unfold saving
  grind

theorem from_right (g : Mix.Grid I A x l r η limit m js)
    (stock : Supply I A (run I A r).periods anchors Z a κ (τ + 4*Param.error I.vertices.length η) δ rings) :
    Supply I A (run I A l).periods anchors Z a κ τ δ rings := by
  refine ⟨stock.fixed,stock.nn,stock.loops,?_⟩
  have := transfer g (complete stock.loops).paths
  have := stock.enough
  grind

include c in
theorem reserve_bridge (pn : 1 ≤ n) (le : directCost I d₀ η limit α p₀ ≤ δ)
    (before : Small I A b (sample I A l t) anchors κ d₀ η limit p₀ δ oldLoops)
    (after : Small I A b (sample I A l t) anchors κ d₀ η limit p₀ δ newLoops)
    (stock : Supply I A (run I A l).periods anchors Z a κ τ δ rings)
    (area : Admissible b (sample I A l t) Z)
    (start : τ ≤ saving I (run I A l).periods anchors (endpoint I A l limit n p₀ d₀ oldLoops))
    (finish : τ + 8*Param.error I.vertices.length η ≤
      saving I (run I A r).periods anchors (endpoint I A r limit n p₀ d₀ newLoops))
    (lo : Ledger I A l (run I A l).periods (run I A l).last us)
    (hi : Ledger I A r (run I A r).periods (run I A r).last ws)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (listed : p ∈ blockList I (run I A l).periods (run I A l).last)
    (left : minimalAt I A b l t zs (inBlock I p)) (right : minimalAt I A b r t zs ys)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : withLoops I A b l r η limit m n p₀ d₀ oldLoops newLoops rings ⊆ slot.menu) :
    let H := endpoint I A l limit n p₀ d₀ oldLoops
    let H' := endpoint I A r limit n p₀ d₀ newLoops
    Bridge slot (4*l) (cost b I A l r η t us ws zs L R (d₀.width I b.a) τ κ H'.length)
      (atPlan I A b l p H) (ordinaryAt I A (reroute b H') r ys) := by
  let P := Eligible I A b (sample I A l t) anchors β (d₀.width I b.a) L R (run I A l).periods δ
  have bk : Backup I A b l r η limit t m js anchors β (d₀.width I b.a) L R a Z κ τ δ rings P :=
    ⟨c.grid,c.pos,stock,area,fun _ m => m.ready,fun _ m => m.low⟩
  obtain ⟨_,last,steps⟩ := passage c pn le before after
  have good := transfer c.grid last.low.1
  exact bk.bridge steps last start (by grind) lo hi incl listed left right target base items


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
