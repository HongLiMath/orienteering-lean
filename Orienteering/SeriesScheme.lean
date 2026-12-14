import Orienteering.SeriesSingle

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

/-- Only the scale, the region to search and two list sizes are used
in the program. The covering vertices are confined to the proof. -/
structure Scheme (V : Type) where
  g : Rat
  base : V → Bool
  small : Nat
  large : Nat

def pool (I : Instance V) (A : V → Bool) (cfg : Scheme V) (lam : Rat) :=
  [] :: catalogAt I A lam cfg.g cfg.base cfg.small

def bank (I : Instance V) (A : V → Bool) (cfg : Scheme V) (l r : Rat) :=
  catalogAt I A l cfg.g cfg.base cfg.large ++ catalogAt I A r cfg.g cfg.base cfg.large

def cutoff (cfg : Scheme V) (points : List V) :=
  points.length*points.length + 2*cfg.large

structure Cover (I : Instance V) (A : V → Bool) (cfg : Scheme V) (t κ : Rat)
    (anchors : List V) (d : Layout V) (η limit : Rat) (p₀ : Nat)
    (Z : Region V) (points : List V) (ceiling δ : Rat) : Prop where
  gp : 0 < cfg.g
  order : cfg.small ≤ cfg.large
  zone : ∃ radius rad,
    Sites I (marks A anchors) cfg.base cfg.g t radius rad points ∧
    Neighborhood I cfg.base radius κ Z ∧
    2*cfg.g + 4*t + 2*radius + 4*rad ≤ κ ∧
    2*ceiling + 2*directCost I d η limit 0 p₀ ≤
      (cfg.small : Rat)*(2*cfg.g - 2*radius - 4*rad) ∧
    2*ceiling + 2*δ ≤ (cfg.large : Rat)*(2*cfg.g - 2*radius - 4*rad)
  enough : directCost I d η limit 0 p₀ + (cfg.small : Rat)*κ ≤ δ

variable {cfg : Scheme V} {points : List V} {ceiling : Rat}

def Heavy (I : Instance V) (A : V → Bool) (cfg : Scheme V) (lam : Rat)
    (anchors : List V) (d : Layout V) (walks : Group V → Pairs V) (points : List V) :=
  Batch.Many I (run I A lam).periods d.groups walks anchors (2*cfg.g) (cutoff cfg points)

include c in
theorem stocks (pos : 0 ≤ lam)
    (u : Cover I A cfg t κ anchors d₀ η limit p₀ Z points ceiling δ)
    (marked : Reserve.Marked d₀.groups walks cfg.base)
    (merged : ∀ j ∈ d₀.groups, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (h : Heavy I A cfg lam anchors d₀ walks points) :
    let fs := (run I A lam).periods
    (∃ ts ∈ pool I A cfg lam, ts.length = cfg.small ∧
      Supply I A fs anchors Z b.x κ ceiling (directCost I d₀ η limit 0 p₀) ts) ∧
    ∃ ts ∈ catalogAt I A lam cfg.g cfg.base cfg.large, Supply I A fs anchors Z b.x κ ceiling δ ts := by
  obtain ⟨radius,rad,sites,zone,len,st,buf⟩ := u.zone
  have sm : Batch.Many I (run I A lam).periods d₀.groups walks anchors (2*cfg.g)
      (points.length*points.length + 2*cfg.small) := by
    obtain ⟨bs,size,sep,sub⟩ := h
    have := u.order
    unfold cutoff at size
    exact ⟨bs,by omega,sep,sub⟩
  obtain ⟨ts,mt,sz,d⟩ := many_supply c.grid.fixed pos c.pos u.gp sites merged marked sm
    c.nonneg len zone st
  obtain ⟨rs,mr,_,k⟩ := many_supply c.grid.fixed pos c.pos u.gp sites merged marked h
    c.nonneg len zone buf
  exact ⟨⟨ts,List.mem_cons_of_mem _ mt,sz,d⟩,rs,mr,k⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
