import Orienteering.BinaryBlockPoly

namespace Orienteering.Binary

namespace Flow
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}

theorem fare_poly (h : Poly c) (a : Poly l) (u : Poly n) :
    Poly fun i => fareCost (c i) (l i) (n i) :=
  let t := a.times u
  let d := (constant 1).plus h
  let r := (mul_poly (d.plus (constant 1))).plus (mul_poly ((t.plus d).plus (constant 1)))
  let v := counter_poly (((t.plus a).plus u).plus (constant 1))
  (r.plus ((constant 2).times v)).plus (constant 8)

theorem extra_poly (h : Poly w) (a : Poly j) : Poly fun i => extraCost (w i) (j i) :=
  ((cost_poly ((h.plus a).plus (constant 1))).plus (counter_poly a)).plus (constant 6)

theorem combine_poly (h : Poly b) (a : Poly c) : Poly fun i => combineCost (b i) (c i) :=
  let d := (h.plus a).plus (constant 1)
  let r := ((d.plus (constant 0)).plus (constant 1)).plus (constant 1)
  ((add_poly (d.plus (constant 1))).plus (add_poly r)).plus (constant 8)

theorem penalty_poly (v : Poly w) (h : Poly c) (d : Poly m)
    (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => penaltyCost (w i) (c i) (m i) (l i) (n i) (j i) :=
  let r := (v.plus (constant 1)).times d
  let f := (fare_poly h a u).plus (sum_poly r d (constant 2))
  let p := combine_poly ((a.times u).plus ((constant 1).plus h)) (r.plus t)
  ((f.plus (extra_poly r t)).plus p).plus (constant 12)

theorem fees_poly (a : Poly k) (d : Poly b) : Poly fun i => feesCost (k i) (b i) :=
  let s := a.plus (constant 1)
  let v := add_poly (((a.plus d).plus (constant 1)).plus (constant 1))
  let z := (((read_poly a).plus v).plus (((constant 8).times s).times s)).plus (constant 8)
  let u := a.times a
  (visit_poly u (z.plus (constant 2))).plus ((constant 12).times (u.plus (constant 1)))

end Flow

end Orienteering.Binary
