import Orienteering.BinaryPriceGrid

namespace Orienteering.Binary

namespace Forest
open Bits Poly
variable {f g j n m H : Nat → Nat}

open Growth
variable {l : Nat → Nat}

theorem grid_width_poly (a : Poly f) : Poly fun i => gridWidth (f i) :=
  let b := ((constant 2).times a).plus (constant 1)
  ((a.plus a).plus a).plus (search_bits_poly a (a.plus a) b)

theorem moment_price_poly (a : Poly f) : Poly fun i => momentsCost (f i) :=
  let d := a.plus (constant 1)
  let m := mul_poly ((a.plus a).plus (constant 1))
  let t := ((constant 12).times d).times d
  (visit_poly d ((m.plus t).plus (constant 4))).plus ((constant 8).times d)

theorem breaks_poly (a : Poly f) : Poly fun i => breaksAtCost (f i) :=
  let d := a.plus (constant 1)
  let r := cost_poly (((a.plus a).plus a).plus (constant 1))
  (((read_poly a).plus (less_poly d)).plus (visit_poly d r)).plus (constant 8)

theorem limit_poly (a : Poly f) : Poly fun i => limitCost (f i) :=
  let r := cost_poly (((a.plus a).plus a).plus (constant 1))
  ((read_poly a).plus r).plus (constant 4)

theorem test_count_poly (a : Poly f) : Poly fun i => Param.testCount (f i) :=
  a.plus (a.times a)

theorem point_count_poly (a : Poly f) : Poly fun i => Param.pointCount (f i) :=
  let d := a.plus (constant 1)
  ((a.times d).plus a).plus (d.times (test_count_poly a))

theorem switches_poly (a : Poly f) : Poly fun i => switchesCost (f i) :=
  let d := test_count_poly a
  let j := ((constant 2).times a).plus (constant 1)
  (visit_poly d (switch_poly a (a.plus a) j)).plus ((constant 16).times (d.plus (constant 1)))

theorem local_poly (a : Poly f) : Poly fun i => localCost (f i) :=
  let d := a.plus (constant 1)
  let b := many_poly a (breaks_poly a) d
  let u := many_poly d (switches_poly a) (test_count_poly a)
  let v := (constant 16).times ((point_count_poly a).plus (constant 1))
  ((((moment_price_poly a).plus b).plus (visit_poly a (limit_poly a))).plus u).plus v

end Forest

end Orienteering.Binary
