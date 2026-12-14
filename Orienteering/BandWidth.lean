import Orienteering.BandAccount

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks
variable {q E d : Nat}

/-- The number of slots and the required radius are constants chosen
before reading the instance. -/
def widthFor (k : Nat) :=
  let reach₀ := k*(2*8 + 3)
  let gap := 2*(4 + reach₀) + 2
  2*(k*gap + 3 + 2*reach₀)

theorem width_eq (k : Nat) (R : Rat) : need R (8*R) k = (widthFor k:Rat)*R := by
  simp only [need,Band.spacing,margin,reach,widthFor,Rat.natCast_mul,Rat.natCast_add]
  grind

theorem wide_enough (pos : 0 < R) (size : widthFor k ≤ q) :
    need R (8*R) k ≤ (settingFor q d R).width := by
  rw [width_eq]
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_succ_of_le size)) (Rat.le_of_lt pos)

/-- Choose the boundary threshold half as large as the exterior one. -/
def beta (R : Rat) := Scales.outside R / 2

theorem beta_eq (R : Rat) : beta R*2 = Scales.outside R :=
  Rat.div_mul_cancel (by decide)

theorem beta_le (pos : 0 < R) : beta R ≤ Scales.outside R := by
  have := (Scales.exterior_pos pos).1
  have := beta_eq R
  grind

theorem expense (pos : 0 < R) (ep : 16777216 ≤ E) :
    33*Scales.tolerance E R ≤ Scales.outside R / 6 := by
  have hp : 0 < E := by omega
  have eq := Precision.toll hp R
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ep)
    (Rat.le_of_lt (Precision.toll_pos hp pos))
  change 16777216 * Scales.tolerance E R ≤ _ at a
  have h := Scales.outside_eq R
  have b : Scales.outside R/6*6 = Scales.outside R := Rat.div_mul_cancel (by decide)
  grind

theorem high_return (pos : 0 < R) (count : 536870912 ≤ k) (ep : 16777216 ≤ E)
    (gain : (k:Rat)*beta R ≤ L) :
    2000*R + 33*Scales.tolerance E R ≤ L/2 := by
  have u := beta_eq R
  have b := Scales.outside_eq R
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count)
    (show 0 ≤ beta R by grind)
  change 536870912 * beta R ≤ _ at le
  have := expense pos ep
  have d : Scales.outside R/6*6 = Scales.outside R := Rat.div_mul_cancel (by decide)
  have e : L/2*2 = L := Rat.div_mul_cancel (by decide)
  grind

end Orienteering.Discount.Carve.Band
