import Orienteering.BinaryLaneFromRadius

namespace Orienteering.Binary

namespace Lanes
open Bits Geometry Refine
open Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
open Calibration
variable {k b w n : Nat} {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
    {R B : Rat} {p : Fraction} {σ : Calibration.Choice} {mode : Mode}
    {S : Tables (Node V (stepsize σ))}

/-- Store the three computed lists before any of the four networks
is used. A projection is just a case split. -/
def three (σ : Calibration.Choice) (S : Tables (Node V (stepsize σ)))
    (k n : Nat) (s t : V) (p : Fraction) (ok : ∀ j, Ready σ S k n s t p j) :=
  let x := lane σ S k n s t p .regular (ok _)
  let y := lane σ S k n s t p .saturated (ok _)
  let z := lane σ S k n s t p .dense (ok _)
  (⟨fun j : Mode => match j with
    | .regular => x.out
    | .saturated => y.out
    | .dense => z.out,x.work+y.work+z.work+12⟩ : Eval _)

def threeCost (σ : Calibration.Choice) (n k : Nat) :=
  let t := laneCost σ n k
  t+t+t+12

theorem three_spec
    (a : Data (subWidth (stepsize σ) I.vertices.length k) S (subdivide I (stepsize σ)) 0)
    (h : Holds k p R) (s t : V) (pos : 0 < R)
    (ok : ∀ j, Ready σ S k I.vertices.length s t p j) :
    let z := three σ S k I.vertices.length s t p ok
    z.out = laneOffers σ I s t pos ∧ z.work ≤ threeCost σ I.vertices.length k := by
  have f := fun j => lane_spec a h s t j pos (ok j)
  constructor
  · funext j
    cases j with
    | regular => exact (f .regular).1
    | saturated => exact (f .saturated).1
    | dense => exact (f .dense).1
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (f .regular).2 (f .saturated).2) (f .dense).2) _

open Poly
open Growth.Completion.Restricted.Series.Loops (composed)

theorem lane_poly (σ : Calibration.Choice) : Bivariate (laneCost σ) := by
  intro n k pn pk
  let l := stepsize σ
  let a := composed (sub_poly l) pn
  let b := a.plus (subdivision_poly l pk)
  let w := ((pk.plus b).plus (constant σ.units)).plus (constant 1073741824)
  let u := divideByCost_poly w (constant 0)
  let v := timesCost_poly w (constant 0)
  let r := (timesCost_poly w u).plus v
  let c := Catalog.run_poly (config σ) a w
  exact (((u.plus (u.plus v)).plus r).plus c).plus ((constant 16).times (w.plus (constant 1)))

theorem three_poly (σ : Calibration.Choice) : Bivariate (threeCost σ) := by
  intro n k pn pk
  let v := lane_poly σ pn pk
  exact ((v.plus v).plus v).plus (constant 12)

end Lanes

end Orienteering.Binary
