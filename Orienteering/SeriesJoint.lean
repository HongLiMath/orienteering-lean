import Orienteering.SeriesSelectSide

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

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}


variable (v₀ : Side I A cfg l limit n p₀ anchors d₀ η walks Z κ ceiling δ leftGoal leftCash oldLoops)
  (v₁ : Side I A cfg r limit n p₀ anchors d₀ η walks Z κ ceiling δ rightGoal rightCash newLoops)

include c v₀ v₁ in
theorem join_menu (pn : 1 ≤ n) (le : directCost I d₀ η limit α p₀ ≤ δ)
    (u : Cover I A cfg t κ anchors d₀ η limit p₀ Z points ceiling δ)
    (area : Admissible b (sample I A l t) Z)
    (start : τ ≤ leftGoal) (finish : τ + 8*Param.error I.vertices.length η ≤ rightGoal)
    (buf : τ + 4*Param.error I.vertices.length η ≤ ceiling)
    (pair : Two I A b l r η limit t m js anchors zs β (d₀.width I b.a) L R us ws p p')
    (left : ordinaryFee (reroute b (endpoint I A l limit n p₀ d₀ oldLoops)) I (run I A l).periods
      us zs anchors (d₀.width I b.a) L R η ≤ res)
    (right : ordinaryFee (reroute b (endpoint I A r limit n p₀ d₀ newLoops)) I (run I A r).periods
      ws zs anchors (d₀.width I b.a) L R η ≤ res)
    (flow : estimate b I A l r η t us ws zs L R d₀ leftCash α κ
      (runPaths I A r limit n p₀ d₀).length ≤ res + ε)
    (pay : cost b I A l r η t us ws zs L R (d₀.width I b.a) τ κ
      (endpoint I A r limit n p₀ d₀ newLoops).length ≤ res + ε) :
    DP.Menu (4*l) ε (jointSlot I A b cfg l r η limit m n p₀ d₀ oldLoops newLoops p p' zs res) := by
  rcases alternatives c.grid v₀ v₁ buf with ⟨l₀,r₀,ok⟩ | ⟨rs,mr,stock⟩
  · apply contain v₀.mem v₁.mem (lines := candidates I A b l r η limit m n p₀ d₀)
      (fun _ m => List.mem_append.mpr (.inl m))
    simp only [l₀,r₀,endpoint,arcs,List.flatMap_nil,List.append_nil] at left right ⊢
    exact c.menu pair (Rat.le_trans c.bound ok) left right flow
  apply contain v₀.mem v₁.mem _ (reserve_menu c pn le (v₀.small c.nonneg u area)
    (v₁.small c.nonneg u area) stock area (Rat.le_trans start v₀.saved)
    (Rat.le_trans finish v₁.saved) pair left right pay)
  exact fun _ m => List.mem_append.mpr (.inr (in_extensions v₀.mem v₁.mem mr m))

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
