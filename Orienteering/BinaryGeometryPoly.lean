import Orienteering.BinaryGeometry

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops
variable {j : Nat → Nat}

variable {u v : Nat → Nat}

variable {t r s : Nat → Nat}
open Refine Calibration

open Growth.Completion.Restricted.Series


theorem coord_bits_poly (m : Nat) (a : Poly f) : Poly fun i => coordinateBits (f i) m :=
  (((constant 3).times a).plus (constant (2*m))).plus (constant 3)

theorem coord_cost_poly (m : Nat) (a : Poly f) : Poly fun i => coordinateCost (f i) m :=
  let w := (coord_bits_poly m a).plus (constant 1)
  let z := (read_poly a).plus (read_poly a)
  let r := (z.plus ((add_poly w).plus (constant 2))).plus (cost_poly w)
  (((r.plus (mul_poly w)).plus (add_poly w)).plus (constant (2*unaryCost (m+1)))).plus (constant 16)

theorem difference_poly (a : Poly f) : Poly fun i => differenceCost (f i) :=
  let l := (less_poly (a.plus (constant 1))).plus (constant 2)
  let r := add_poly (((a.plus a).plus (constant 1)).plus (constant 1))
  (l.plus (r.plus (constant 2))).plus (constant 4)

theorem refined_dist_poly (m : Nat) (a : Poly f) :
    Poly fun i => refinedDistCost (f i) m :=
  let c := coord_cost_poly m a
  let d := ((c.plus c).plus (difference_poly (coord_bits_poly m a))).plus (constant 6)
  let r := less_poly ((subdivision_poly m a).plus (constant 1))
  (a.times ((d.plus r).plus (constant 8))).plus (constant 1)

theorem matrix_poly (a : Poly f) (b : Poly g) (c : Poly j) :
    Poly fun i => matrixCost (f i) (g i) (j i) :=
  let d := visit_poly (a.times a) (b.plus (constant 2))
  let h := visit_poly a (c.plus (constant 2))
  (d.plus h).plus ((constant 16).times (((a.times a).plus a).plus (constant 1)))

theorem subdivision_cost_poly (m : Nat) : Bivariate (subdivisionCost m) := by
  intro N k a b
  have u := composed (sub_poly m) a
  have d := matrix_poly u (refined_dist_poly m b) (read_poly b)
  have x := ((constant ((m+1)*(m+1))).plus u).plus (a.times (constant m))
  exact (d.plus ((constant 32).times (x.plus (constant 1)))).plus (constant 6)

end Orienteering.Binary
