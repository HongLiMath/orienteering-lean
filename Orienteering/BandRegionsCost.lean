import Orienteering.BandRegionsClock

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
variable {M : Nat}

omit [DecidableEq V] in
theorem allowance (rates : Carve.Precision.Rates I.vertices.length M cfg.small α η)
    (tp : 0 ≤ t) (width : κ ≤ α) (left : anchors.length ≤ M)
    (right : d₀.groups.length ≤ M) (size : d₀.units + d₀.transitions.length ≤ M)
    (cap : (scale M cfg.large:Rat)*t ≤ α)
    (precise : precision I d₀.groups η limit p₀ ≤ 2*α)
    (cheap : total (metric I) d₀.transitions ≤ α)
    (b : Plan V) (L R : Gap.Slot V → Rat) (ρ : Rat) :
    fees I b cfg anchors (pad b.x d₀ anchors cfg.large) d₀ L R η limit t p₀ ≤
      total L b.gaps + total R b.gaps + 9*α ∧
    surcharge I.vertices.length cfg d₀ η t α κ
      (12*ρ + 4*t + Param.error I.vertices.length η) ≤ 24*ρ + 27*α := by
  obtain ⟨time,le⟩ := reserve_time left right b.x cfg tp cap
  constructor
  · have := rates.vertices
    unfold fees allowanceAt
    grind
  have h := rates.surcharge (cfg := cfg) tp time width size rfl
  have := rates.price
  unfold surcharge at h ⊢
  grind

theorem paid {lines : List (DP.Arc V)} (m : Meets I b lines zs W)
    (bound : W ≤ δ) : Meets I b lines zs δ := by
  obtain ⟨e,me,w,h,u,v,k⟩ := m
  exact ⟨e,me,w,h,u,v,by grind⟩

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
