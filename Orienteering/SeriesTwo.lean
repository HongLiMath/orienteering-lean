import Orienteering.SeriesMenu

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

open Addition
variable {lines : List (DP.Arc V)} {p' : V → Bool} {res : Rat}

variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)


structure Two (I : Instance V) (A : V → Bool) (b : Plan V) (l r η limit t : Rat)
    (m : Nat) (js : List Job) (anchors zs : List V) (β W : Rat) (L R : Gap.Slot V → Rat)
    (us ws : V → List (Atom V)) (p p' : V → Bool) : Prop where
  grid : Mix.Grid I A b.x l r η limit m js
  pos : 0 ≤ t
  incl : ∀ z, A z = true → z ∈ route b.x b.y zs
  low : Ledger I A l (run I A l).periods (run I A l).last us
  high : Ledger I A r (run I A r).periods (run I A r).last ws
  left : Listed I A b l t zs p
  right : Listed I A b r t zs p'

variable (u₀ : Two I A b l r η limit t m js anchors zs β W L R us ws p p')

include u₀ in
theorem Two.pair (ready : Ready I A b (sample I A l t) anchors β W L R H) :
    Pair I A (reroute b H) l r η limit t m js us ws anchors zs β W L R :=
  ⟨u₀.grid,u₀.low,u₀.high,u₀.pos,ready.merged,ready.paths,ready.suit.priced,u₀.incl⟩

include u₀ in
theorem Two.menu (before : Ready I A b (sample I A l t) anchors β W L R H)
    (after : Ready I A b (sample I A l t) anchors β W L R H')
    (go : ∀ slot : DP.Slot V, slot.target = reward I b.x b.y zs → slot.base = baseline I b zs →
      lines ⊆ slot.menu → Bridge slot (4*l) τ (atPlan I A b l p H) (atPlan I A b r p' H'))
    (left : ordinaryFee (reroute b H) I (run I A l).periods us zs anchors W L R η ≤ res)
    (right : ordinaryFee (reroute b H') I (run I A r).periods ws zs anchors W L R η ≤ res)
    (pay : τ ≤ res + δ) :
    DP.Menu (4*l) δ (makeSlot I A b l r H H' p p' zs res lines) := by
  have v := (u₀.pair after).rightRules
  have next : Ready I A b (sample I A r t) anchors β W L R H' :=
    ⟨Mix.Merged.later (u₀.grid.samples u₀.pos) after.merged,after.paths,after.suit⟩
  exact assemble u₀.grid.sides.1
    (u₀.left.price u₀.grid.sides.1 (u₀.pair before).leftRules before)
    (u₀.right.price u₀.grid.sides.2.2 v next) go left right pay

include c in
theorem Data.menu (pair : Two I A b l r η limit t m js anchors zs β (d₀.width I b.a) L R us ws p p')
    (amount : total (pricesAt I A l r η p₀ walks) d₀.groups ≤ err)
    (left : ordinaryFee (reroute b (runPaths I A l limit n p₀ d₀)) I (run I A l).periods
      us zs anchors (d₀.width I b.a) L R η ≤ res)
    (right : ordinaryFee (reroute b (runPaths I A r limit n p₀ d₀)) I (run I A r).periods
      ws zs anchors (d₀.width I b.a) L R η ≤ res)
    (pay : estimate b I A l r η t us ws zs L R d₀ err α κ
      (runPaths I A r limit n p₀ d₀).length ≤ res + δ) :
    DP.Menu (4*l) δ (makeSlot I A b l r (runPaths I A l limit n p₀ d₀)
      (runPaths I A r limit n p₀ d₀) p p' zs res (candidates I A b l r η limit m n p₀ d₀)) := by
  obtain ⟨a,k,_⟩ := c.construct
  apply pair.menu (a.ready c.ready) (k.ready c.ready) _ left right pay
  intro slot target base items
  exact c.bridge amount pair.low pair.high pair.incl pair.left.mem pair.left.cut pair.right.cut
    target base items


end Series

end Restricted

end Orienteering.Growth.Completion
