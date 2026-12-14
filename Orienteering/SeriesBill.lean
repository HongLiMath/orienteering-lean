import Orienteering.SeriesReady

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


variable {cash : Rat}

def movement (I : Instance V) (d : Layout V) (cash : Rat) :=
  2*(cash + total (metric I) d.transitions) - d.gain I/2

theorem Placed.movement (d : Placed I A anchors a fs amount α d₀ H)
    (h : History I A lam fs s) (sep : Batch.Disjoint d₀.groups)
    (skip : ∀ j ∈ d₀.groups, ∀ v ∈ anchors, ¬ j.zone.vet v)
    (account : total amount d₀.groups ≤ cash) :
    total (metric I) H + d₀.width I a - 4*prices fs (unit H anchors) ≤
      Series.movement I d₀ cash + 2*α := by
  have le := d.saving h sep skip
  have eq := Rat.div_mul_cancel (a := d₀.gain I) (show (2 : Rat) ≠ 0 by decide)
  unfold Series.movement
  grind

theorem Rooted.test (d : Rooted I A anchors H) : Weights (unit H anchors) := by
  constructor
  · apply if_neg
    rintro ⟨⟨v,m,_⟩,none⟩
    obtain ⟨x,k,_,_⟩ := d.anchored v m
    exact none ⟨x,k,trivial⟩
  intro D
  unfold unit
  split <;> grind

theorem Rooted.change (d : Rooted I A anchors H)
    (g : Mix.Grid I A x l r η limit m js) :
    prices (run I A l).periods (unit H anchors) ≤
      prices (run I A r).periods (unit H anchors) + 2*Param.error I.vertices.length η :=
  (endpoint_prices g.here g.pair g.fixed g.mesh
    (fun v => Rat.le_trans (g.diam v) g.cover) d.test).1

noncomputable def baseCost (b : Plan V) (I : Instance V) (fs : List (Frame V))
    (us : V → List (Atom V)) (zs : List V) (L R : Gap.Slot V → Rat) :=
  2*prices fs (across b.x b.y) - 2*slack I.d (I.vertices.flatMap us) b.x b.y zs +
    total L b.gaps + total R b.gaps

def edgeError (N : Nat) (η t : Rat) :=
  4*((N : Rat)*Param.charge N η) + 4*(2*Param.error N η) + 6*t

def extra (N n : Nat) (η t α κ : Rat) :=
  greatest (2*α + 6*t + κ) (Mix.rounding N n η t)
    (edgeError N η t + 8*Param.error N η)

def upper (a b : Rat) := if a ≤ b then b else a

noncomputable def balance (b : Plan V) (I : Instance V) (A : V → Bool)
    (l r : Rat) (us ws : V → List (Atom V)) (zs : List V) (L R : Gap.Slot V → Rat) :=
  upper (baseCost b I (run I A l).periods us zs L R)
    (baseCost b I (run I A r).periods ws zs L R)

noncomputable def estimate (b : Plan V) (I : Instance V) (A : V → Bool) (l r η t : Rat)
    (us ws : V → List (Atom V)) (zs : List V) (L R : Gap.Slot V → Rat)
    (d : Layout V) (cash α κ : Rat) (h : Nat) :=
  balance b I A l r us ws zs L R + movement I d cash +
    extra I.vertices.length (h+6*I.vertices.length+1) η t α κ

theorem balance_le (b : Plan V) (I : Instance V) (A : V → Bool) (l r : Rat)
    (us ws : V → List (Atom V)) (zs : List V) (L R : Gap.Slot V → Rat) :
    baseCost b I (run I A l).periods us zs L R ≤ balance b I A l r us ws zs L R ∧
    baseCost b I (run I A r).periods ws zs L R ≤ balance b I A l r us ws zs L R := by
  unfold balance upper
  split <;> grind

theorem extra_le (N n : Nat) (η t α κ : Rat) (nn : 0 ≤ η) :
    2*α + 6*t + κ ≤ extra N n η t α κ ∧
    Mix.rounding N n η t ≤ extra N n η t α κ ∧
    edgeError N η t + 8*Param.error N η ≤ extra N n η t α κ ∧
    edgeError N η t ≤ extra N n η t α κ := by
  unfold extra
  have := error_pos N nn
  obtain ⟨p,q,r⟩ := greatest_bounds (2*α + 6*t + κ) (Mix.rounding N n η t)
    (edgeError N η t + 8*Param.error N η)
  exact ⟨p,q,r,by grind⟩


end Series

end Restricted

end Orienteering.Growth.Completion
