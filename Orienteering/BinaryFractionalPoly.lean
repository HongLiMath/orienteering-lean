import Orienteering.BinarySolvePathPoly

namespace Orienteering.Binary

namespace Flow
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}
variable {H t i : Nat → Nat}

theorem rounds_poly (a : Poly k) (d : Poly b) (u : Poly c) (v : Poly l) (e : Poly m)
    (s : Poly n) (h : Poly H) (y : Poly t) :
    Poly fun i => roundsCost (k i) (b i) (c i) (l i) (m i) (n i) (H i) (t i) :=
  let f := (constant 4).times ((h.times (s.plus (constant 1))).plus (constant 1))
  (y.times (((step_poly a d u v e s h).plus f).plus (constant 6))).plus (constant 1)

theorem count_poly (s : Poly n) (h : Poly H) (v : Poly i) :
    Poly fun x => countCost (n x) (H x) (i x) :=
  let w := (h.times (s.plus (constant 1))).plus (constant 2)
  let l := w.times w
  let r := v.times l
  let m := (((((s.plus h).plus v).plus w).plus l).plus r).plus (v.times r)
  (constant 8).times (counter_poly (m.plus (constant 1)))

theorem fractional_poly (a : Poly k) (d : Poly b) (e : Poly m)
    (s : Poly n) (h : Poly H) (v : Poly i) :
    Poly fun x => fractionalCost (k x) (b x) (m x) (n x) (H x) (i x) :=
  let u := price_cap_poly s h v
  let t := ceiling_bits_poly s h v
  let r := rounds_poly a d u t e s h (v.times t)
  let z := ((constant 6).times e).plus (constant 2)
  ((z.plus r).plus (count_poly s h v)).plus (constant 12)

end Flow

end Orienteering.Binary
