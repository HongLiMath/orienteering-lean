import Orienteering.BitsFlowTrace
import Orienteering.BitsGrid
import Orienteering.BandFieldTable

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
variable {jobs : List Job} {η : Rat} {G : Nat}
open Discount.Carve.Band.Boundary.Whole.Sweep.Metered

theorem table_bound (a : ∀ r ∈ jobs, Raw b r.data) (sz : Growth.Param.Size jobs m G)
    (l : Size b L) (d : Size b η) :
    ∀ z ∈ (Discount.Carve.Band.Boundary.Whole.Sweep.Metered.Fields.table jobs L η m).out,
      Size (gridBits G b) z := by
  rw [Discount.Carve.Band.Boundary.Whole.Sweep.Metered.Fields.table_eq]
  exact grid_bound a sz.order l d sz.ticks

theorem endpoints_bound (a : ∀ r ∈ jobs, Raw b r.data) (sz : Growth.Param.Size jobs m G)
    (l : Size b L) (d : Size b η) (mem : (x,y) ∈ neighbors (grid jobs L η m)) :
    0 ≤ x ∧ x ≤ y ∧ Size (gridBits G b) x ∧ Size (gridBits G b) y := by
  have pair := neighbor_pair.mp mem
  have gap := ordered_gap (top_nonnegative _ _) pair
  have small := grid_bound a sz.order l d sz.ticks
  obtain ⟨u,v,e⟩ := pair
  exact ⟨gap.low,gap.order,small x (by rw [e]; simp),small y (by rw [e]; simp)⟩

def zoneTrace (I : Instance V) (A : V → Bool) (L : Rat) (Z : Zone V)
    (qs : List (V × V)) (n k p j b : Nat) (lam : Rat) :=
  let N := I.vertices.length
  let vs := zoneBlocks I A lam Z qs j
  FlowTrace b n k p (blockVisit N j) (frameRoom N) I (zoneCost I Z qs n p L vs) vs qs

/-- The two endpoint runs may be entirely different. They satisfy
the same bound even if they use distinct forests and distinct flows. -/
theorem adjacent_flows (a : ∀ r ∈ jobs, Raw b r.data) (sz : Growth.Param.Size jobs m G)
    (l : Size b L) (d : Size b η) (mem : (x,y) ∈ neighbors (grid jobs L η m))
    (h : Raw b I) (A : V → Bool) (Z : Zone V) (hi : I.vertices.length ≤ n)
    (len : qs.length ≤ k) (p j : Nat) :
    let B := zoneBits I.vertices.length n k p b b (gridBits G b)
    zoneTrace I A L Z qs n k p j B x ∧ zoneTrace I A L Z qs n k p j B y := by
  obtain ⟨lo,ord,s,t⟩ := endpoints_bound a sz l d mem
  exact ⟨h.zone_trace A s lo l Z hi len p j,
    h.zone_trace A t (Rat.le_trans lo ord) l Z hi len p j⟩

end Orienteering.Bits
