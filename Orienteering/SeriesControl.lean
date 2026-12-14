import Orienteering.SeriesVariation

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

variable {v₀ v₁ : Choice V}


/-- Pay this amount, less half of the reversed distances, once
per interval. The separating prices enter only the interpolation. -/
def fees (I : Instance V) (b : Plan V) (cfg : Scheme V) (anchors points : List V)
    (d : Layout V) (L R : Gap.Slot V → Rat) (η limit t : Rat) (p₀ : Nat) :=
  total L b.gaps + total R b.gaps +
    2*(allowanceAt I d anchors (cutoff cfg points) p₀ η limit t + total (metric I) d.transitions) +
    4*((I.vertices.length : Rat)*Param.charge I.vertices.length η)

def regular (I : Instance V) (b : Plan V) (cfg : Scheme V) (anchors points : List V)
    (d : Layout V) (L R : Gap.Slot V → Rat) (η limit t : Rat) (p₀ : Nat) :=
  fees I b cfg anchors points d L R η limit t p₀ - d.gain I/2

def surcharge (N : Nat) (cfg : Scheme V) (d : Layout V) (η t α κ bound : Rat) :=
  2*bound + 16*Param.error N η + overhead N (tall N d cfg) η t α κ

theorem ordinary_bound (h : History I A lam fs s) (lg : Ledger I A lam fs s rows)
    (sub : es.Sublist (steps b.x b.y zs)) (cfg : Scheme V) (anchors points : List V)
    (d : Layout V) (L R : Gap.Slot V → Rat) (η limit t : Rat) (p₀ : Nat) :
    basic I b d rows zs L R (funds I cfg anchors points d η limit t p₀ es rows) η ≤
      regular I b cfg anchors points d L R η limit t p₀ := by
  have a := interior_slack h lg sub
  rw [interior_price h lg] at a
  unfold basic movement funds regular fees
  grind

theorem exterior_bound (h : History I A lam fs s) (lg : Ledger I A lam fs s rows)
    (sub : es.Sublist (steps b.x b.y zs))
    (ctrl : Prune.Path.Control I.d (I.vertices.flatMap rows) b.x b.y zs es err) :
    prices fs (across b.x b.y) -
      (slack I.d (I.vertices.flatMap rows) b.x b.y zs - Prune.Path.inside I.d (I.vertices.flatMap rows) es)
      ≤ err := by
  have eq : total (separation b.x b.y) (I.vertices.flatMap rows) = prices fs (across b.x b.y) :=
    lg.measure (across b.x b.y)
  rcases ctrl with small | ⟨outs,ls,allow,T,H,ρ,φ,ψ,r,m,split,geometry,maximal,full,height,win,usable,bound⟩
  · have := (lg.comparison h b.x b.y zs sub).spec.2
    grind
  have := maximal_bound sub split geometry.dominated maximal (loss := 6*ρ) (by grind) win usable
  grind

theorem adjusted_bound (h : History I A lam fs s) (lg : Ledger I A lam fs s rows)
    (sub : es.Sublist (steps b.x b.y zs))
    (ctrl : Prune.Path.Control I.d (I.vertices.flatMap rows) b.x b.y zs es err) (nn : 0 ≤ η)
    (cfg : Scheme V) (anchors points : List V) (d : Layout V) (L R : Gap.Slot V → Rat)
    (limit t : Rat) (p₀ : Nat) :
    adjusted I b d fs rows zs L R (funds I cfg anchors points d η limit t p₀ es rows) ≤
      regular I b cfg anchors points d L R η limit t p₀ + 2*err := by
  have a := exterior_bound h lg sub ctrl
  have ch := Rat.mul_nonneg (show (0:Rat) ≤ (I.vertices.length:Rat) from Rat.natCast_nonneg)
    (Rat.le_trans nn (charge_ge I.vertices.length nn))
  unfold adjusted baseCost movement funds regular fees
  grind

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
