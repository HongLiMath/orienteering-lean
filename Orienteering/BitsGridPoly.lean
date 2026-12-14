import Orienteering.BitsAdjacent

namespace Orienteering.Bits

open Poly Discount.Recovery Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation
variable {N n k p g b j m c : Nat → Nat}

theorem input_poly (u : Poly n) (a : Poly b) :
    Poly fun i => inputBits (n i) (b i) :=
  (((u.times u).plus u).plus (constant 1)).times a

theorem price_poly (u : Poly n) (a : Poly b) :
    Poly fun i => priceBits (b i) (n i) :=
  let x := a.plus ((constant 2).times (((constant 5).times u).plus (constant 4)))
  x.plus x

theorem grid_bits_poly (u : Poly n) (a : Poly b) :
    Poly fun i => gridBits (n i) (b i) :=
  ((u.plus ((constant 2).times a)).plus (constant 1)).plus
    (price_poly ((constant 3).times u) (input_poly u (u.plus a)))

theorem probing_poly (u : Poly n) (a : Poly b) (v : Poly j) :
    Poly fun i => probing (b i) (j i) (n i) :=
  let w := ((constant 3).times (v.plus (price_poly u a))).plus (constant 4)
  let h := (constant 2).times (((constant 5).times u).plus (constant 3))
  ((constant 10).times ((a.plus w).plus h)).plus (constant 6)

theorem growth_bits_poly (u : Poly n) (a : Poly b) (v : Poly j) :
    Poly fun i => growthBits (n i) (b i) (j i) :=
  ((input_poly u a).plus v).plus
    ((constant 2).times ((constant 5).times ((constant 3).times u)))

theorem zone_bits_poly (v : Poly N) (u : Poly n) (s : Poly k) (r : Poly p)
    (a : Poly b) (d : Poly c) (w : Poly j) :
    Poly fun i => zoneBits (N i) (n i) (k i) (p i) (b i) (c i) (j i) :=
  let weight := growth_bits_poly v a w
  let slots := ((constant 3).times v).times v
  let head := (s.times u).plus ((constant 1).plus d)
  let tail := ((weight.plus (constant 1)).times slots).plus r
  let lim := ((head.plus tail).plus (constant 1)).plus (constant 1)
  weight.plus ((a.plus lim).plus (constant 1))

end Orienteering.Bits
