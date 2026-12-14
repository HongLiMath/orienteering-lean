import Orienteering.BitsUniform
import Orienteering.BandAxisApproximation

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

def pairBits (h : Nat) := gridBits h h + joint h h h h h h

theorem pair_bits_poly : Poly pairBits :=
  (grid_bits_poly Poly.input Poly.input).plus joint_poly

/-- A common bound on both endpoint multipliers and the rational
quantities in every fractional and rounding iteration on both sides.
The scale H bounds the sizes of the jobs, the path length parameter,
the number of demands, the precision parameter, and the bit lengths
of their numerical inputs. -/
theorem both_sides (a : ∀ r ∈ jobs, Raw b r.data) (sz : Growth.Param.Size jobs m G)
    (l : Size b L) (d : Size b η) (mem : (x,y) ∈ neighbors (grid jobs L η m))
    (h : Raw b I) (A : V → Bool) (Z : Zone V) (hi : I.vertices.length ≤ n)
    (len : qs.length ≤ k) (p j : Nat) {H : Nat}
    (u : n ≤ H) (v : k ≤ H) (w : p ≤ H) (r : b ≤ H) (e : G ≤ H) :
    Size (pairBits H) x ∧ Size (pairBits H) y ∧
      zoneBound (pairBits H) I A L Z qs n k p j x ∧
      zoneBound (pairBits H) I A L Z qs n k p j y := by
  obtain ⟨_,_,left,right⟩ := endpoints_bound a sz l d mem
  have grid := Nat.le_trans (grid_increase e r) (Nat.le_add_right _ (joint H H H H H H))
  have flow := Nat.le_trans (joint_bound (Nat.le_trans hi u) u v w r e)
    (Nat.le_add_left _ (gridBits H H))
  obtain ⟨t,s⟩ := adjacent_flows a sz l d mem h A Z hi len p j
  exact ⟨left.mono grid,right.mono grid,FlowTrace.bound t flow,FlowTrace.bound s flow⟩

end Orienteering.Bits
