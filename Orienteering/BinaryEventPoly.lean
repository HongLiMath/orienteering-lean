import Orienteering.BinaryStartWidth

namespace Orienteering.Binary

namespace Forest
open Bits Poly
variable {f g j n m H : Nat → Nat}


theorem fill_poly (a : Poly f) (b : Poly g) :
    Poly fun i => fillCost (f i) (g i) :=
  (visit_poly a (b.plus (constant 2))).plus (constant 4)

theorem deposit_poly (a : Poly f) (b : Poly g) :
    Poly fun i => depositCost (f i) (g i) :=
  (((read_poly a).plus (mul_poly ((b.plus a).plus (constant 1)))).plus
    (find_time_poly a)).plus (constant 8)

theorem scan_poly (a : Poly f) (u : Poly g) : Poly fun i => scanCost (f i) (g i) :=
  ((constant 32).times (a.plus (constant 1))).times (((a.plus u).plus u).plus (constant 1))

theorem gap_bits_poly (a : Poly f) (u : Poly g) : Poly fun i => gapBits (f i) (g i) :=
  (((a.plus u).plus (constant 1)).plus u).plus (constant 1)

theorem slack_poly (a : Poly f) (u : Poly g) : Poly fun i => slackCost (f i) (g i) :=
  let c := (add_poly ((gap_bits_poly a u).plus (constant 1))).plus (constant 2)
  ((((read_poly a).plus c).plus c).plus ((constant 2).times (scan_poly a u))).plus (constant 8)

theorem join_bid_poly (a : Poly f) (u : Poly g) : Poly fun i => joinBidCost (f i) (g i) :=
  let v := (gap_bits_poly a u).plus (constant 1)
  let p := (slack_poly a u).plus (cost_poly (v.plus (constant 1)))
  ((p.plus (cost_poly v)).plus ((constant 8).times (scan_poly a u))).plus (constant 24)

theorem enumerate_poly (a : Poly f) (u : Poly g) :
    Poly fun i => enumerationCost (f i) (g i) :=
  let p := many_poly a (visit_poly a (join_bid_poly a u)) a
  let q := visit_poly a (((constant 5).times (scan_poly a u)).plus (constant 12))
  (p.plus q).plus ((constant 4).times ((a.times a).plus (constant 1)))

theorem next_poly (a : Poly f) (u : Poly g) : Poly fun i => nextCost (f i) (g i) :=
  let v := ((gap_bits_poly a u).plus (constant 1)).plus (constant 1)
  let p := (((a.times a).plus a).times ((less_poly v).plus (constant 12))).plus (constant 1)
  (((enumerate_poly a u).plus p).plus (scan_poly a u)).plus (constant 6)

end Forest

end Orienteering.Binary
