import Orienteering.BinaryCatalogFromTables

namespace Orienteering.Binary

namespace Lanes
open Bits Geometry Refine
open Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
open Calibration
variable {k b w n : Nat} {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
    {R B : Rat} {p : Fraction} {σ : Calibration.Choice} {mode : Mode}
    {S : Tables (Node V (stepsize σ))}

def capacity (σ : Calibration.Choice) (k b : Nat) := k+b+σ.units+1073741824

def meshValue (σ : Calibration.Choice) (w : Nat) (p : Fraction) :=
  divideBy w ⟨p,0⟩ σ.units

def widthValue (w : Nat) (p : Fraction) : Mode → Eval Fraction
  | .regular | .saturated => divideBy w ⟨p,0⟩ 1073741824
  | .dense => Geometry.times w 25 ⟨p,0⟩

def radiusValue (w : Nat) (p : Fraction) : Mode → Eval Fraction
  | .regular => Geometry.times w 8 (divideBy w ⟨p,0⟩ 8192)
  | .saturated | .dense => Geometry.times w 200 ⟨p,0⟩

def widthCost (w : Nat) := divideByCost w 0 + timesCost w 0
def radiusCost (w : Nat) := timesCost w (divideByCost w 0) + timesCost w 0

theorem base (h : Holds k p R) : Value k 0 ⟨p,0⟩ R := ⟨h,Nat.le_refl _⟩

theorem mesh_ok (h : Holds k p R) (a : k+σ.units ≤ w) :
    Value w (divideByCost w 0) (meshValue σ w p) (σ.mesh R) :=
  ((base h).divideBy (Nat.le_refl _) a).bound a

theorem width_ok (h : Holds k p R) (a : k+1073741824 ≤ w) (j : Mode) :
    Value w (widthCost w) (widthValue w p j) (widthOf R j) := by
  cases j with
  | regular | saturated =>
    exact ((base h).divideBy (Nat.le_refl 1073741824) a).mono a (Nat.le_add_right ..)
  | dense =>
    have u : 25+k ≤ w := by omega
    exact ((base h).times (Nat.le_refl 25) u).mono u (Nat.le_add_left ..)

theorem radius_ok (h : Holds k p R) (a : k+1073741824 ≤ w) (j : Mode) :
    Value w (radiusCost w) (radiusValue w p j) (radiusOf R j) := by
  cases j with
  | regular =>
    have u : 8+(k+8192) ≤ w := by omega
    have v := (base h).divideBy (Nat.le_refl 8192) (show k+8192 ≤ w by omega)
    exact (v.times (Nat.le_refl 8) u).mono u (Nat.le_add_right ..)
  | saturated | dense =>
    have u : 200+k ≤ w := by omega
    exact ((base h).times (Nat.le_refl 200) u).mono u (Nat.le_add_left ..)

end Lanes

end Orienteering.Binary
