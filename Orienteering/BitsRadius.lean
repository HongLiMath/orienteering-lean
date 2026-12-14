import Orienteering.BitsBivariate

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}
open Calibration
variable {σ : Calibration.Choice} {mode : Mode}

def radiusBits (b : Nat) := b+b+1+b+1

omit [DecidableEq V] in
theorem Raw.guess (h : Raw b I) (mem : R ∈ Grid.guesses I a) : Size (radiusBits b) R := by
  obtain ⟨x,_,l⟩ := List.mem_flatMap.mp mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp l
  exact ((h.dist x y).add (h.dist a x)).sub (h.dist a y)

omit [DecidableEq V] in
theorem Raw.radius (h : Raw b I) (mem : R ∈ Grid.radii I) : Size (radiusBits b) R := by
  obtain ⟨x,_,l⟩ := List.mem_flatMap.mp mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp l
  exact (h.dist x y).mono (by unfold radiusBits; omega)

theorem mesh_size (σ : Calibration.Choice) (u : Size b R) :
    Size (b+σ.units) (σ.mesh R) := u.div (Size.index (Nat.le_refl _))

theorem width_size (u : Size b R) (mode : Mode) :
    Size (b+30) (widthOf R mode) := by
  have a : Size 30 1073741824 := Size.nat (m := 1073741824) (by decide)
  have z : Size 5 25 := Size.nat (m := 25) (by decide)
  cases mode with
  | regular | saturated => exact u.div a
  | dense => exact (z.mul u).mono (by omega)

theorem span_size (u : Size b R) (mode : Mode) :
    Size (b+16) (radiusOf R mode) := by
  have a : Size 13 8192 := Size.nat (m := 8192) (by decide)
  have v : Size 3 8 := Size.nat (m := 8) (by decide)
  have z : Size 8 200 := Size.nat (m := 200) (by decide)
  cases mode with
  | regular => exact (v.mul (u.div a)).mono (by omega)
  | saturated | dense => exact (z.mul u).mono (by omega)

def laneBits (σ : Calibration.Choice) (N b : Nat) :=
  requestBits (config σ) (orderSub (stepsize σ) N) (subdivisionBits b (stepsize σ))
    (radiusBits b + σ.units)

theorem lane_bits_poly (σ : Calibration.Choice) : Bivariate (laneBits σ) := by
  intro n b u v
  have radius : Poly (fun i => radiusBits (b i)) :=
    ((((v.plus v).plus (Poly.constant 1)).plus v).plus (Poly.constant 1))
  exact request_poly (config σ) (composed (sub_poly _) u) (subdivision_poly _ v)
    (radius.plus (Poly.constant _))

end Orienteering.Bits
