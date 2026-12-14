import Orienteering.BinaryPrepare

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops
variable {j : Nat → Nat}

variable {u v : Nat → Nat}

variable {t r s : Nat → Nat}
open Refine Calibration


theorem walk_width_poly (a : Poly f) (b : Poly g) :
    Poly fun i => walkWidth (f i) (g i) :=
  let w := Bits.radius_poly a
  ((((a.plus (constant 1)).times b).plus w).plus ((constant 1).plus w)).plus (constant 1)

theorem march_time_poly (a : Poly f) (w : Poly j) (b : Poly g) :
    Poly fun i => marchCost (f i) (j i) (g i) :=
  let r := read_poly a
  (b.times ((r.plus (add_poly (w.plus (constant 1)))).plus (constant 8))).plus r

theorem list_time_poly (a : Poly f) (b : Poly g) :
    Poly fun i => listCost (f i) (g i) :=
  let m := (b.times ((constant 2).times (a.plus (constant 1)))).plus (constant 1)
  let u := (m.plus (read_poly a)).plus (add_poly (Binary.width_poly a |>.plus (constant 1)))
  (a.times (u.plus (constant 8))).plus (constant 1)

theorem fee_time_poly (a : Poly f) (w : Poly j) (b : Poly g) :
    Poly fun i => feeCost (f i) (j i) (g i) :=
  let z := add_poly (w.plus (constant 1))
  let r := read_poly a
  let p := (((march_time_poly a w b).plus r).plus r).plus z
  let q := (p.plus (z.plus (constant 2))).plus (step_cost_poly a w)
  ((q.plus (mul_poly (w.plus (constant 1)))).plus z).plus (constant 24)

theorem find_time_poly (a : Poly f) : Poly fun i => findCost (f i) :=
  (a.times ((constant 2).times (a.plus (constant 1)))).plus (constant 1)

theorem new_time_poly (a : Poly f) (b : Poly g) :
    Poly fun i => newCost (f i) (g i) :=
  let u := find_time_poly a
  ((visit_poly b ((u.plus u).plus (constant 3))).plus (list_time_poly a b)).plus (constant 4)

theorem offer_time_poly (a : Poly f) (w : Poly j) (o : Poly t) (b : Poly g) :
    Poly fun i => offerCost (f i) (j i) (t i) (g i) :=
  let m := b.plus (constant 2)
  let z := (new_time_poly a m).plus (fee_time_poly a w b)
  let y := ((step_cost_poly a w).plus z).plus ((constant 64).times (o.plus (constant 1)))
  (y.plus ((constant 8).times m)).plus (constant 12)

end Orienteering.Binary
