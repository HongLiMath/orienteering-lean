import Orienteering.SeriesEndpoint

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


def outputAt (I : Instance V) (A : V → Bool) (b : Plan V) (lam : Rat) (p : V → Bool) :=
  plain I b (run I A lam).periods (inBlock I p)

noncomputable def ordinaryFee (b : Plan V) (I : Instance V) (fs : List (Frame V))
    (rows : V → List (Atom V)) (zs anchors : List V) (W : Rat)
    (L R : Gap.Slot V → Rat) (η : Rat) :=
  W + total L b.gaps + total R b.gaps - 2*slack I.d (I.vertices.flatMap rows) b.x b.y zs -
    Loops.saving I fs anchors b.H + 4*((I.vertices.length : Rat)*Param.charge I.vertices.length η)

def baseline (I : Instance V) (b : Plan V) (zs : List V) :=
  2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x))

structure Listed (I : Instance V) (A : V → Bool) (b : Plan V)
    (lam t : Rat) (zs : List V) (p : V → Bool) : Prop where
  mem : p ∈ blockList I (run I A lam).periods (run I A lam).last
  cut : minimalAt I A b lam t zs (inBlock I p)

structure PricedEnd (I : Instance V) (A : V → Bool) (b : Plan V) (lam μ : Rat)
    (zs : List V) (p : V → Bool) (H : Pairs V) (fee : Rat) : Prop where
  mem : outputAt I A (reroute b H) lam p ∈ ordinaryList I A (reroute b H) lam
  credit : (outputAt I A (reroute b H) lam p).credit = atPlan I A b lam p H
  cost : (outputAt I A (reroute b H) lam p).cost ≤ baseline I b zs +
    4*μ*((outputAt I A (reroute b H) lam p).credit - reward I b.x b.y zs) + fee

theorem listed_exists (I : Instance V) (A : V → Bool) (b : Plan V) (pos : 0 ≤ lam)
    (t : Rat) (fixed : A b.x) (zs : List V) : ∃ p, Listed I A b lam t zs p := by
  obtain ⟨p,m,w⟩ := selected (record I A pos).1 (Growth.connected I pos fixed) fixed
    (sample I A lam t) (vertices b.x b.y zs)
  exact ⟨p,m,w⟩

theorem Listed.price (pos : 0 ≤ lam) (d : Listed I A b lam t zs p)
    (a : Allowed I A lam μ (Param.charge I.vertices.length η) (run I A lam).periods
      (run I A lam).last rows (vertices b.x b.y zs) ps)
    (ready : Ready I A b (sample I A lam t) anchors β W L R H) :
    PricedEnd I A b lam μ zs p H
      (ordinaryFee (reroute b H) I (run I A lam).periods rows zs anchors W L R η) := by
  have ok := domain d.cut.sub ready.merged ready.paths
  obtain ⟨credit,le⟩ := plain_spec (b := reroute b H) (xs := inBlock I p)
    a ok d.cut.block ready.suit.priced (Growth.connected I pos ready.suit.fixed) ready.paths
  refine ⟨List.mem_map.mpr ⟨p,d.mem,rfl⟩,credit,?_⟩
  simp only [outputAt,ordinaryFee,baseline,reroute] at le ⊢
  grind


end Series

end Restricted

end Orienteering.Growth.Completion
