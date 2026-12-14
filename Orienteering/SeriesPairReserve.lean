import Orienteering.SeriesTwo
import Orienteering.SeriesReserveBridge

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

variable {p' : V → Bool} {res : Rat}

include c in
theorem reserve_menu (pn : 1 ≤ n) (le : directCost I d₀ η limit α p₀ ≤ δ)
    (before : Small I A b (sample I A l t) anchors κ d₀ η limit p₀ δ oldLoops)
    (after : Small I A b (sample I A l t) anchors κ d₀ η limit p₀ δ newLoops)
    (stock : Supply I A (run I A l).periods anchors Z a κ τ δ rings)
    (area : Admissible b (sample I A l t) Z)
    (start : τ ≤ saving I (run I A l).periods anchors (endpoint I A l limit n p₀ d₀ oldLoops))
    (finish : τ + 8*Param.error I.vertices.length η ≤
      saving I (run I A r).periods anchors (endpoint I A r limit n p₀ d₀ newLoops))
    (pair : Two I A b l r η limit t m js anchors zs β (d₀.width I b.a) L R us ws p p')
    (left : ordinaryFee (reroute b (endpoint I A l limit n p₀ d₀ oldLoops)) I (run I A l).periods
      us zs anchors (d₀.width I b.a) L R η ≤ res)
    (right : ordinaryFee (reroute b (endpoint I A r limit n p₀ d₀ newLoops)) I (run I A r).periods
      ws zs anchors (d₀.width I b.a) L R η ≤ res)
    (pay : cost b I A l r η t us ws zs L R (d₀.width I b.a) τ κ
      (endpoint I A r limit n p₀ d₀ newLoops).length ≤ res + ε) :
    DP.Menu (4*l) ε (makeSlot I A b l r (endpoint I A l limit n p₀ d₀ oldLoops)
      (endpoint I A r limit n p₀ d₀ newLoops) p p' zs res
      (withLoops I A b l r η limit m n p₀ d₀ oldLoops newLoops rings)) := by
  obtain ⟨u,v,_⟩ := passage c pn le before after
  apply pair.menu u.ready v.ready _ left right pay
  intro slot target base items
  exact reserve_bridge c pn le before after stock area start finish pair.low pair.high pair.incl
    pair.left.mem pair.left.cut pair.right.cut target base items

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
