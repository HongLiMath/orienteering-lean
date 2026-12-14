import Orienteering.BinaryPairPaths

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}
variable {H t i : Nat → Nat}
variable {h r u a d e f g p q : Nat → Nat}

theorem integer_poly (a : Poly k) (u : Poly b) (v : Poly m)
    (s : Poly n) (y : Poly l) (z : Poly j) :
    Poly fun i => integerCost (k i) (b i) (m i) (n i) (l i) (j i) :=
  let N := round_room_poly s y z v
  let h := z.times (ceiling_bits_poly s y z)
  let g := integralCost_poly a N u h (residualBits_poly v u) (residualCost_poly a u v)
  let r := (g.plus (cost_poly (h.plus (constant 1)))).plus (count_poly s y z)
  (r.plus (counter_poly h)).plus ((constant 8).times (N.plus (constant 1)))

theorem pair_poly (a : Poly k) (u : Poly b) (v : Poly m)
    (s : Poly n) (y : Poly l) (z : Poly j) :
    Poly fun i => pairCost (k i) (b i) (m i) (n i) (l i) (j i) :=
  let N := round_room_poly s y z v
  let g := Discount.Recovery.Pairing.cost_poly (N.plus (N.times a)) y
  let t := ((constant 4).times (a.plus (constant 1))).times g
  ((integer_poly a u v s y z).plus t).plus (constant 6)
end Rounding

end Flow

end Orienteering.Binary
