import Orienteering.BitsGridPoly

namespace Orienteering.Bits

open Poly Discount.Recovery Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation
variable {N n k p g b j m c : Nat → Nat}

theorem rate_bits_poly (u : Poly n) (a : Poly b) :
    Poly fun i => rateBits (n i) (b i) :=
  let left := (((u.times u).plus a).plus (constant 1)).times u
  let right := ((a.plus ((u.times u).plus u)).plus (constant 1)).times u
  (left.plus right).plus (constant 1)

theorem pivot_bits_poly (u : Poly n) (a : Poly b) (d : Poly c) :
    Poly fun i => pivotBits (n i) (b i) (c i) :=
  (rate_bits_poly u a).plus (((d.plus u).plus (constant 2)).plus ((u.times u).plus u))

theorem ceiling_bits_poly (u : Poly n) (s : Poly k) (r : Poly p) :
    Poly fun i => ceilingBound (n i) (k i) (p i) :=
  let v := (s.times (u.plus (constant 1))).plus (constant 2)
  r.times (v.times v)

theorem price_cap_poly (u : Poly n) (s : Poly k) (r : Poly p) :
    Poly fun i => priceCap (n i) (k i) (p i) :=
  let K := ceiling_bits_poly u s r
  (r.times K).times ((K.plus (s.times (u.plus (constant 1)))).plus (constant 3))

theorem flow_price_poly (u : Poly n) (s : Poly k) (r : Poly p) (a : Poly b) (d : Poly m) :
    Poly fun i => flowPriceBits (b i) (n i) (k i) (p i) (m i) :=
  let K := ceiling_bits_poly u s r
  let term := a.plus (((price_cap_poly u s r).plus K).plus (constant 1))
  ((K.plus a).plus ((term.plus (constant 1)).times d)).plus (constant 1)

theorem room_bits_poly (u : Poly n) (s : Poly k) (r : Poly p) (d : Poly m) :
    Poly fun i => roundingRoom (n i) (k i) (p i) (m i) :=
  (((constant 3).times u).plus ((constant 2).times
    (d.plus (response_poly u s r)))).plus (constant 1)

theorem weight_bits_poly (u : Poly n) (s : Poly k) (r : Poly p) (d : Poly m) :
    Poly fun i => flowWeightBits (n i) (k i) (p i) (m i) :=
  let room := room_bits_poly u s r d
  (r.times (ceiling_bits_poly u s r)).plus
    (room.times (((room.times room).plus room).plus (constant 3)))

def flowBits (b n k p m : Nat) :=
  priceCap n k p + (flowPriceBits b n k p m + 1)*(n+1) +
  residualBits m b + pivotBits (roundingRoom n k p m) (b+residualBits m b)
    (flowWeightBits n k p m)

theorem flow_bits_poly (u : Poly n) (s : Poly k) (r : Poly p) (a : Poly b) (d : Poly m) :
    Poly fun i => flowBits (b i) (n i) (k i) (p i) (m i) := by
  have arc := flow_price_poly u s r a d
  have path := (arc.plus (constant 1)).times (u.plus (constant 1))
  have rc := (a.plus ((a.plus (constant 1)).times d)).plus (constant 1)
  have pi := pivot_bits_poly (room_bits_poly u s r d) (a.plus rc) (weight_bits_poly u s r d)
  exact (((price_cap_poly u s r).plus path).plus rc).plus pi

end Orienteering.Bits
