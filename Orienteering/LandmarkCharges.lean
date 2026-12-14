import Orienteering.LandmarkListSize
import Orienteering.SeriesControl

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


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}


variable {settings : Settings V}

theorem balance_bound (grid : Mix.Grid I A b.x l r η limit m js)
    (lo : Ledger I A l (run I A l).periods (run I A l).last us)
    (hi : Ledger I A r (run I A r).periods (run I A r).last ws)
    (zs : List V) (L R : Gap.Slot V → Rat) :
    balance b I A l r us ws zs L R ≤
      baseCost b I (run I A l).periods us zs L R + 8*Param.error I.vertices.length η := by
  have diff := (endpoint_prices grid.here grid.pair grid.fixed grid.mesh grid.reach
    (Loops.split_weights (vertices b.x b.y zs))).2
  have nn := error_pos I.vertices.length grid.mesh
  unfold balance upper
  rw [Loops.base_test lo,Loops.base_test hi]
  split <;> grind

/-- The gain in the short solution pays for the price of interior edges.
Only the exterior estimate is charged to a cut. -/
theorem cost_bound (grid : Mix.Grid I settings.fixed b.x settings.price r η limit m js)
    (lo : Ledger I settings.fixed settings.price (settings.frames I)
      (run I settings.fixed settings.price).last us)
    (hi : Ledger I settings.fixed r (run I settings.fixed r).periods (run I settings.fixed r).last ws)
    (sub : es.Sublist (steps b.x b.y zs))
    (control : Control I.d (I.vertices.flatMap us) b.x b.y zs es err)
    (D₀ W t : Rat) (L R : Gap.Slot V → Rat) (k : Nat) :
    Loops.cost b I settings.fixed settings.price r η t us ws zs L R W
        (floorGain I settings D₀ η es) 0 k ≤
      2*err + W + total L b.gaps + total R b.gaps - 1000000000*D₀ +
        20*Param.error I.vertices.length η +
        extra I.vertices.length (k+6*I.vertices.length+1) η t 0 0 := by
  have hist := (record I settings.fixed grid.sides.1).1
  have ext := Loops.exterior_bound hist lo sub control
  have pos : 0 ≤ Landmark.insideCost I settings es := inside_pos grid.sides.1 es
  have eq : Landmark.insideCost I settings es = Prune.Path.inside I.d (I.vertices.flatMap us) es :=
    interior_price hist lo es
  have bal := balance_bound grid lo hi zs L R
  unfold baseCost at bal
  unfold Loops.cost floorGain
  grind

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
