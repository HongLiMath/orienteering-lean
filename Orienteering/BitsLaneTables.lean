import Orienteering.BitsCoreTables

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}

open Growth.Completion.Restricted.Series
open Loops.Accuracy (extent stepSize times)
variable {cfg : Landmarks.Config} {guess : Landmarks.Guess V} {A : V → Bool}
open Calibration
variable {σ : Calibration.Choice}
variable {js : List Job} {H D : Nat} {v : Job}


def laneTableBits (σ : Calibration.Choice) (N b : Nat) :=
  innerTableBits (config σ) (orderSub (stepsize σ) N) (subdivisionBits b (stepsize σ))
    (radiusBits b + σ.units)

theorem radius_poly {f : Nat → Nat} (p : Poly f) :
    Poly fun i => radiusBits (f i) :=
  (((p.plus p).plus (Poly.constant 1)).plus p).plus (Poly.constant 1)

theorem lane_table_poly (σ : Calibration.Choice) : Bivariate (laneTableBits σ) := by
  intro n b u v
  have N := composed (sub_poly (stepsize σ)) u
  have B := subdivision_poly (stepsize σ) v
  have L := (radius_poly v).plus (Poly.constant σ.units)
  have q := composed (order_poly (config σ)) N
  have r := composed (scanSize_poly (config σ)) N
  exact ((q.plus r).plus B).plus (book_bits_poly _ N B L)

def LaneTables (B : Nat) (σ : Calibration.Choice) (I : Instance V) (x y : V)
    (hR : 0 < R) (mode : Mode) :=
  InnerTables B (config σ) (subdivide I (stepsize σ)) (.inl x) (.inl y)
    (σ.mesh R) (radiusOf R mode) (Calibration.valid σ mode hR).nn

theorem Raw.lane_tables (h : Raw b I) (σ : Calibration.Choice) (x y : V)
    (mem : R ∈ Grid.radii I) (hR : 0 < R) (mode : Mode)
    (le : laneTableBits σ I.vertices.length b ≤ H) : LaneTables H σ I x y hR mode := by
  apply (h.subdivision (stepsize σ)).inner_tables (config σ) (.inl x) (.inl y)
    (mesh_size σ (h.radius mem)) (radiusOf R mode) (Calibration.valid σ mode hR).nn
  rw [show (subdivide I (stepsize σ)).vertices.length = orderSub (stepsize σ) I.vertices.length from all_length ..]
  exact le

end Orienteering.Bits
