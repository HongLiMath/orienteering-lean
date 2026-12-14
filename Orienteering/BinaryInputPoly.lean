import Orienteering.BinaryFeesPoly

namespace Orienteering.Binary

namespace Flow
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}

theorem limit_bits_poly (v : Poly w) (h : Poly c) (d : Poly m)
    (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => limitBits (n i) (l i) (j i) (m i) (w i) (c i) :=
  let r := ((v.plus (constant 1)).times d).plus t
  let p := (a.times u).plus ((constant 1).plus h)
  ((p.plus r).plus (constant 1)).plus (constant 1)

theorem prepare_poly (s : Poly k) (v : Poly w) (h : Poly c) (d : Poly m)
    (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => prepareCost (k i) (w i) (c i) (m i) (l i) (n i) (j i) :=
  let e := fees_poly s (limit_bits_poly v h d a u t)
  let f := (penalty_poly v h d a u t).plus e
  (f.plus ((constant 4).times (a.plus (constant 1)))).plus (constant 6)

theorem input_width_poly (s : Poly k) (v : Poly w) (h : Poly c) (d : Poly N)
    (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => inputWidth (k i) (w i) (c i) (N i) (l i) (n i) (j i) :=
  let f := limit_bits_poly v h (room_poly d) a u t
  v.plus ((s.plus f).plus (constant 1))

theorem from_poly (s : Poly k) (v : Poly w) (h : Poly c) (d : Poly N)
    (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => fromCost (k i) (w i) (c i) (N i) (l i) (n i) (j i) :=
  let r := prepare_poly s v h (room_poly d) a u t
  ((blocks_poly s v a).plus r).plus ((constant 8).times (s.plus (constant 1)))

theorem opening_poly (s : Poly k) (v : Poly b) (h : Poly c) (d : Poly N)
    (a : Poly l) (u : Poly n) (t : Poly j) :
    Poly fun i => openingCost (k i) (b i) (c i) (N i) (l i) (n i) (j i) :=
  let r := Forest.capacity_poly s (constant 0) v ((constant 3).times s)
  ((Forest.produce_poly s v).plus (from_poly s r h d a u t)).plus (constant 6)

end Flow

end Orienteering.Binary
