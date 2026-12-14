import Orienteering.BitsPivotData

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

open Discount.Recovery
variable {I : Instance V} {ps : Prices V} {K : Rat}
  {g : V × V → Rat} {qs us : List (V × V)} {l p : Nat}

open Growth.Param Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation
variable [DecidableEq V] {tree : Wood V}
variable {A : V → Bool} {lam L : Rat} {Z : Zone V}

/-- Bit bounds for both phases of the flow computation. No assumption
about the existence of a comparison flow is used. -/
structure FlowTrace (b n k p j m : Nat) (I : Instance V) (g : V × V → Rat)
    (bs : List (Block V)) (qs : List (V × V)) : Prop where
  prices : ∀ i ≤ iterations qs n p, PriceBounds m b (priceCap n k p)
    (pricesAt I g qs n j m (ceilingRate qs n p) (initial bs) i)
  paths : ∀ i ≤ iterations qs n p, ∀ us : List (V × V), us.length ≤ n+1 →
    let K := (ceilingRate qs n p : Rat)
    let ps := pricesAt I g qs n j m K (initial bs) i
    Size ((flowPriceBits b n k p m+1)*(n+1))
      (total (fun e => (Fraction.quote g j K e ps).out) us)
  residual : ∀ e, Size (residualBits m b) (Discount.residual g bs e)
  rounding : ∀ i ≤ 2*(bs.length+(fractionalRun I g j m bs qs n p).out.length)+1,
    PivotData (pivotBits (roundingRoom n k p m) (b+residualBits m b) (flowWeightBits n k p m))
      I g bs (afterMoves I g bs qs n k p j m i)

theorem FlowInput.trace (a : FlowInput b m g bs)
    (hi : I.vertices.length ≤ n) (len : qs.length ≤ k) (p j : Nat) :
    FlowTrace b n k p j m I g bs qs where
  prices := flow_prices I g n p j a.size a.weight len
  paths := fun i h _ l => flow_path I n p j a.cost a.size a.weight len i h l
  residual := residual_size a.cost a.weight a.size
  rounding := fun i h => (flow_rounding hi len a.size a.weight g p j i h).pivot
    I a.size a.weight a.cost

theorem Raw.zone_trace (h : Raw b I) (A : V → Bool) (a : Size l lam) (pos : 0 ≤ lam)
    (L₀ : Size c L) (Z : Zone V) (hi : I.vertices.length ≤ n)
    (len : qs.length ≤ k) (p j : Nat) :
    let N := I.vertices.length
    let vs := zoneBlocks I A lam Z qs j
    FlowTrace (zoneBits N n k p b c l) n k p (blockVisit N j) (frameRoom N)
      I (zoneCost I Z qs n p L vs) vs qs :=
  (h.zone A a pos L₀ Z len n p j).trace hi len p _

end Orienteering.Bits
