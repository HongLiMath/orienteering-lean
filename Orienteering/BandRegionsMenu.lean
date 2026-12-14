import Orienteering.BandRegionsJoin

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

namespace Regions
variable {v₀ v₁ : Choice V}

include c in
theorem chosen_menu (pn : 1 ≤ n) (le : directCost I d₀ η limit α p₀ ≤ δ)
    (size : directCost I d₀ η limit 0 p₀ + (cfg.small : Rat)*κ ≤ δ)
    (areaL : Admissible b (sample I A l t) leftZone)
    (areaR : Admissible b (sample I A l t) rightZone)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (a₀ : Selected I A b cfg l η limit t κ δ n p₀ anchors points zs es d₀ walks leftZone v₀)
    (a₁ : Selected I A b cfg r η limit t κ δ n p₀ anchors points zs es d₀ walks rightZone v₁)
    (low : Paid I A b cfg l η limit t p₀ anchors points zs es d₀ L R res err v₀.rows)
    (high : Paid I A b cfg r η limit t p₀ anchors points zs es d₀ L R res err v₁.rows)
    (room : err + overhead I.vertices.length (tall I.vertices.length d₀ cfg) η t α κ ≤ res + ε) :
    DP.Menu (4*l) ε (entry I A b cfg l r η limit m n p₀ d₀ v₀ v₁ zs res) := by
  have pair : Two I A b l r η limit t m js anchors zs β (d₀.width I b.a) L R
      v₀.rows v₁.rows v₀.cut v₁.cut :=
    ⟨c.grid,c.pos,incl,a₀.ledger,a₁.ledger,a₀.listed,a₁.listed⟩
  have diff := funds_dist c.grid a₀.ledger a₁.ledger cfg anchors points d₀ t p₀ es
  have help := interpolation_bound c a₁.side.mem diff low.2 high.2 room
  refine join_menu c a₀.side a₁.side pn le size areaL areaR ?_ ?_ ?_ pair
    (a₀.side.ordinary low.1) (a₁.side.ordinary high.1) help.1 help.2
  · have := (gap_change I d₀ diff).1
    unfold goalAt
    grind
  · grind
  have := ceiling_bound c c.grid.sides.2.2 a₁.ledger es cfg points
  have := error_pos I.vertices.length c.grid.mesh
  grind
include c in
theorem interval_menu (pn : 1 ≤ n) (le : directCost I d₀ η limit α p₀ ≤ δ)
    (size : directCost I d₀ η limit 0 p₀ + (cfg.small : Rat)*κ ≤ δ)
    (areaL : Admissible b (sample I A l t) leftZone)
    (areaR : Admissible b (sample I A l t) rightZone)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (a₀ : Selected I A b cfg l η limit t κ δ n p₀ anchors points zs es d₀ walks leftZone v₀)
    (a₁ : Selected I A b cfg r η limit t κ δ n p₀ anchors points zs es d₀ walks rightZone v₁)
    (sub : es.Sublist (steps b.x b.y zs))
    (ctrl : Prune.Path.Control I.d (I.vertices.flatMap v₀.rows) b.x b.y zs es err)
    (room : surcharge I.vertices.length cfg d₀ η t α κ err ≤ ε) :
    DP.Menu (4*l) ε (entry I A b cfg l r η limit m n p₀ d₀ v₀ v₁ zs
      (regular I b cfg anchors points d₀ L R η limit t p₀)) := by
  have h := (record I A c.grid.sides.1).1
  have h' := (record I A c.grid.sides.2.2).1
  have low := ordinary_bound h a₀.ledger sub cfg anchors points d₀ L R η limit t p₀
  have high := ordinary_bound h' a₁.ledger sub cfg anchors points d₀ L R η limit t p₀
  have start := adjusted_bound h a₀.ledger sub ctrl c.grid.mesh cfg anchors points d₀ L R limit t p₀
  have diff := funds_dist c.grid a₀.ledger a₁.ledger cfg anchors points d₀ t p₀ es
  have finish := adjusted_change c.grid a₀.ledger a₁.ledger diff b d₀ zs L R
  have := error_pos I.vertices.length c.grid.mesh
  let budget := regular I b cfg anchors points d₀ L R η limit t p₀ +
    2*err + 16*Param.error I.vertices.length η
  apply chosen_menu c pn le size areaL areaR incl a₀ a₁ (err := budget)
  · exact ⟨low,by unfold budget; grind⟩
  · exact ⟨high,by unfold budget; grind⟩
  unfold surcharge at room
  unfold budget
  grind


end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
