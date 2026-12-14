import Orienteering.BinaryLaneScales

namespace Orienteering.Binary

namespace Lanes
open Bits Geometry Refine
open Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
open Calibration
variable {k b w n : Nat} {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
    {R B : Rat} {p : Fraction} {σ : Calibration.Choice} {mode : Mode}
    {S : Tables (Node V (stepsize σ))}

def Ready (σ : Calibration.Choice) (S : Tables (Node V (stepsize σ)))
    (k n : Nat) (s t : V) (p : Fraction) (j : Mode) :=
  let w := capacity σ k (subWidth (stepsize σ) n k)
  Catalog.Ready (config σ) S w (.inl s) (.inl t) (meshValue σ w p).out
    (widthValue w p j).out (radiusValue w p j).out

theorem ready (a : Data (subWidth (stepsize σ) n k) S (subdivide I (stepsize σ)) 0)
    (h : Holds k p R) (s t : V) (j : Mode) (pos : 0 < R) :
    Ready σ S k n s t p j := by
  let b := subWidth (stepsize σ) n k
  let w := capacity σ k b
  have u : k+1073741824 ≤ w := by unfold w capacity; omega
  have d := Mixing.widen a (show b ≤ w by unfold w capacity; omega)
  have g := mesh_ok h (show k+σ.units ≤ w by unfold w capacity; omega)
  exact Catalog.ready d g.number (width_ok h u j).number (radius_ok h u j).number
    (config σ) (.inl s) (.inl t) (Calibration.valid σ j pos).nn

def lane (σ : Calibration.Choice) (S : Tables (Node V (stepsize σ)))
    (k n : Nat) (s t : V) (p : Fraction) (j : Mode) (ok : Ready σ S k n s t p j) :=
  let w := capacity σ k (subWidth (stepsize σ) n k)
  let g := meshValue σ w p
  let q := widthValue w p j
  let a := radiusValue w p j
  let z := Catalog.run (config σ) S w (.inl s) (.inl t) g.out q.out a.out ok
  (⟨z.out,g.work+q.work+a.work+z.work+16*(w+1)⟩ : Eval _)

def laneCost (σ : Calibration.Choice) (n k : Nat) :=
  let w := capacity σ k (subWidth (stepsize σ) n k)
  divideByCost w 0+widthCost w+radiusCost w+
    Catalog.runCost (config σ) (orderSub (stepsize σ) n) w+16*(w+1)

theorem lane_spec
    (a : Data (subWidth (stepsize σ) I.vertices.length k) S (subdivide I (stepsize σ)) 0)
    (h : Holds k p R) (s t : V) (j : Mode) (pos : 0 < R)
    (ok : Ready σ S k I.vertices.length s t p j) :
    let z := lane σ S k I.vertices.length s t p j ok
    z.out = laneOffers σ I s t pos j ∧ z.work ≤ laneCost σ I.vertices.length k := by
  let b := subWidth (stepsize σ) I.vertices.length k
  let w := capacity σ k b
  have u : k+1073741824 ≤ w := by unfold w capacity; omega
  have d := Mixing.widen a (show b ≤ w by unfold w capacity; omega)
  have g := mesh_ok h (show k+σ.units ≤ w by unfold w capacity; omega)
  have q := width_ok h u j
  have v := radius_ok h u j
  obtain ⟨e,c⟩ := Catalog.run_spec d g.number q.number v.number
    (config σ) (.inl s) (.inl t) (Calibration.valid σ j pos).nn ok
  have eq : (subdivide I (stepsize σ)).vertices.length = orderSub (stepsize σ) I.vertices.length :=
    all_length ..
  rw [eq] at c
  exact ⟨e,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add g.work q.work) v.work) c) _⟩

end Lanes

end Orienteering.Binary
