import Orienteering.SeriesExtraBound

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


noncomputable def basic (I : Instance V) (b : Plan V) (d : Layout V)
    (rows : V → List (Atom V)) (zs : List V) (L R : Gap.Slot V → Rat) (cash η : Rat) :=
  total L b.gaps + total R b.gaps - 2*slack I.d (I.vertices.flatMap rows) b.x b.y zs +
    movement I d cash + 4*((I.vertices.length : Rat)*Param.charge I.vertices.length η)

noncomputable def adjusted (I : Instance V) (b : Plan V) (d : Layout V) (fs : List (Frame V))
    (rows : V → List (Atom V)) (zs : List V) (L R : Gap.Slot V → Rat) (cash : Rat) :=
  baseCost b I fs rows zs L R + movement I d cash

theorem Side.ordinary (d : Side I A cfg lam limit n p₀ anchors d₀ η walks Z κ ceiling δ
      (goalAt I b.a d₀ cash) cash ts)
    (le : basic I b d₀ rows zs L R cash η ≤ res) :
    ordinaryFee (reroute b (endpoint I A lam limit n p₀ d₀ ts)) I (run I A lam).periods
      rows zs anchors (d₀.width I b.a) L R η ≤ res := by
  have k := d.saved
  unfold goalAt at k
  unfold basic at le
  simp only [ordinaryFee,reroute]
  grind

omit [DecidableEq V] in
theorem gap_change (I : Instance V) (d : Layout V)
    (diff : Param.Dist leftCash rightCash (4*Param.error I.vertices.length η)) :
    Param.Dist (movement I d leftCash) (movement I d rightCash)
      (8*Param.error I.vertices.length η) := by
  unfold Param.Dist movement at *
  grind

theorem balance_bound (diff : Param.Dist leftCash rightCash (4*Param.error I.vertices.length η))
    (lo : adjusted I b d₀ (run I A l).periods us zs L R leftCash ≤ err)
    (hi : adjusted I b d₀ (run I A r).periods ws zs L R rightCash ≤ err) (nn : 0 ≤ η) :
    balance b I A l r us ws zs L R + movement I d₀ leftCash ≤ err + 8*Param.error I.vertices.length η ∧
    balance b I A l r us ws zs L R + movement I d₀ rightCash ≤ err + 8*Param.error I.vertices.length η := by
  obtain ⟨u,v⟩ := gap_change I d₀ diff
  have := error_pos I.vertices.length nn
  unfold adjusted at lo hi
  unfold balance upper
  split <;> grind

include c in
theorem interpolation_bound (mem : newLoops ∈ pool I A cfg r)
    (diff : Param.Dist leftCash rightCash (4*Param.error I.vertices.length η))
    (lo : adjusted I b d₀ (run I A l).periods us zs L R leftCash ≤ err)
    (hi : adjusted I b d₀ (run I A r).periods ws zs L R rightCash ≤ err)
    (room : err + overhead I.vertices.length (tall I.vertices.length d₀ cfg) η t α κ ≤ res + ε) :
    let τ := goalAt I b.a d₀ rightCash - 8*Param.error I.vertices.length η
    estimate b I A l r η t us ws zs L R d₀ leftCash α κ (runPaths I A r limit n p₀ d₀).length ≤ res + ε ∧
    cost b I A l r η t us ws zs L R (d₀.width I b.a) τ κ
      (endpoint I A r limit n p₀ d₀ newLoops).length ≤ res + ε := by
  have a := (cost_le (edge_le c cfg) I.vertices.length c.grid.mesh t α κ).1
  have d := (cost_le (height_bound c mem) I.vertices.length c.grid.mesh t α κ).2
  obtain ⟨u,v⟩ := balance_bound diff lo hi c.grid.mesh
  dsimp only [estimate,cost,goalAt,tall] at *
  grind

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
