import Orienteering.BinaryLocalPricePoly

namespace Orienteering.Binary

namespace Forest
open Bits Poly
variable {f g j n m H : Nat → Nat}

open Growth
variable {l : Nat → Nat}

theorem cap_poly (a : Poly f) : Poly fun i => capCost (f i) :=
  let o := constant 1
  let d := (a.plus (constant 0)).plus o
  let r := (read_poly a).plus (less_poly (a.plus o))
  ((r.plus (add_poly (d.plus o))).plus (cost_poly ((d.plus a).plus o))).plus (constant 12)

theorem top_poly (a : Poly f) : Poly fun i => topCost (f i) (f i) :=
  let d := less_poly ((((constant 2).times a).plus (constant 1)).plus (constant 1))
  let u := (a.times (((cap_poly a).plus d).plus (constant 8))).plus (constant 1)
  (a.times ((u.plus d).plus (constant 8))).plus (constant 2)

theorem order_poly (a : Poly f) (b : Poly g) :
    Poly fun i => orderCost (f i) (g i) :=
  let d := less_poly (a.plus (constant 1))
  let u := (b.times ((d.plus d).plus (constant 12))).plus (constant 1)
  let p := (b.times (d.plus (constant 8))).plus (constant 3)
  let v := (b.times (p.plus (constant 4))).plus (constant 2)
  (u.plus v).plus ((constant 6).times (b.plus (constant 1)))

theorem grid_poly (a : Poly f) : Poly fun i => gridCost (f i) :=
  let p := point_count_poly a
  let d := many_poly a (local_poly a) p
  let r := order_poly (grid_width_poly a) (a.times p)
  (((top_poly a).plus d).plus r).plus (constant 10)

end Forest

end Orienteering.Binary
