import Orienteering.BinaryFractionalRun

namespace Orienteering.Binary

namespace Flow
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}
variable {H t i : Nat → Nat}

theorem cross_poly (a : Poly k) : Poly fun i => crossCost (k i) :=
  let z := a.plus (constant 1)
  (((constant 8).times z).times z).plus (constant 6)

theorem reduction_poly (a : Poly k) (d : Poly b) (v : Poly c) (h : Poly l) :
    Poly fun i => reductionCost (k i) (b i) (c i) (l i) :=
  let x := (v.plus h).plus (constant 1)
  let u := (add_poly (x.plus (constant 1))).plus (constant 2)
  let f := d.plus x
  let z := u.plus (mul_poly (f.plus (constant 1)))
  ((z.plus (cross_poly a)).plus (mul_poly ((f.plus (constant 0)).plus (constant 1)))).plus
    (constant 12)

theorem toll_bits_poly (d : Poly b) (v : Poly c) (h : Poly l) (e : Poly m) :
    Poly fun i => tollBits (m i) (b i) (c i) (l i) :=
  let t := d.plus ((v.plus h).plus (constant 1))
  ((h.plus d).plus ((t.plus (constant 1)).times e)).plus (constant 1)

theorem quote_poly (a : Poly k) (d : Poly b) (v : Poly c) (h : Poly l) (e : Poly m) :
    Poly fun i => quoteCost (k i) (b i) (c i) (l i) (m i) :=
  let t := d.plus ((v.plus h).plus (constant 1))
  let x := sum_poly ((t.plus (constant 1)).times e) e (reduction_poly a d v h)
  let u := ((read_poly a).plus (mul_poly ((h.plus d).plus (constant 1)))).plus (constant 4)
  let r := add_poly ((toll_bits_poly d v h e).plus (constant 1))
  ((u.plus x).plus r).plus (constant 6)

theorem shift_poly (a : Poly k) (u : Poly m) : Poly fun i => shiftCost (k i) (m i) :=
  let t := (((u.plus (constant 1)).plus (constant 1)).plus (constant 1))
  ((sum_poly u u (cross_poly a)).plus ((add_poly t).plus (constant 2))).plus (constant 4)

theorem clip_poly (a : Poly w) : Poly fun i => clipCost (w i) :=
  let t := less_poly (a.plus (constant 1))
  (t.plus t).plus (constant 10)

theorem adjust_poly (a : Poly k) (v : Poly c) (h : Poly l) (s : Poly n) :
    Poly fun i => adjustCost (k i) (c i) (l i) (n i) :=
  let u := (v.plus ((s.plus (constant 1)).plus (constant 1))).plus (constant 1)
  let d := (shift_poly a s).plus (add_poly (u.plus (constant 1)))
  (d.plus (clip_poly (h.plus u))).plus (constant 8)

end Flow

end Orienteering.Binary
