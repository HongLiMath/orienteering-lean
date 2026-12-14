import Orienteering.BinarySwitchPrice

namespace Orienteering.Binary

namespace Forest
open Bits Poly
variable {f g j n m H : Nat → Nat}

open Growth
variable {l : Nat → Nat}

theorem term_poly (a : Poly f) (u : Poly g) :
    Poly fun i => termCost (f i) (g i) :=
  let d := ((gap_bits_poly a u).plus (constant 1)).plus (constant 1)
  (((scan_poly a u).plus (slack_poly a u)).plus (cost_poly d)).plus (constant 6)

theorem middle_poly (a : Poly f) (u : Poly g) :
    Poly fun i => midCost (f i) (g i) :=
  let d := ((a.plus u).plus (constant 1)).plus (constant 1)
  ((add_poly d).plus (cost_poly (d.plus (constant 1)))).plus (constant 4)

theorem inner_poly (u : Poly l) : Poly fun i => innerCost (l i) :=
  let d := (u.plus u).plus (constant 2)
  ((middle_poly u u).plus (middle_poly d u)).plus (constant 4)

theorem inside_poly (u : Poly l) : Poly fun i => innerBits (l i) :=
  ((constant 3).times u).plus (constant 4)

theorem root_poly (a : Poly l) (b : Poly j) : Poly fun i => rootCost (l i) (j i) :=
  let d := a.plus b
  let p := mul_poly (d.plus (constant 1))
  let t := (d.plus d).plus (constant 1)
  let s := (b.plus b).plus (constant 1)
  let u := (add_poly (t.plus (constant 1))).plus (constant 2)
  let v := (add_poly (s.plus (constant 1))).plus (constant 2)
  let w := cost_poly ((t.plus s).plus (constant 1))
  ((((p.plus p).plus u).plus v).plus w).plus (constant 14)

theorem delta_bits_poly (a : Poly f) (b : Poly g) : Poly fun i => deltaBits (f i) (g i) :=
  let u := (gap_bits_poly a b).plus (constant 1)
  (u.plus u).plus (constant 1)

theorem delta_poly (a : Poly f) (b : Poly g) : Poly fun i => deltaCost (f i) (g i) :=
  let d := term_poly a b
  let r := (add_poly ((delta_bits_poly a b).plus (constant 1))).plus (constant 2)
  ((d.plus d).plus r).plus (constant 6)

theorem crossing_poly (a : Poly f) (b : Poly g) (u : Poly l) :
    Poly fun i => crossingCost (f i) (g i) (l i) :=
  let d := delta_poly a b
  ((d.plus d).plus (root_poly u (delta_bits_poly a b))).plus (constant 6)

theorem term_count_poly (a : Poly f) : Poly fun i => Param.termCount (f i) :=
  (a.plus (a.times (a.times (constant 2)))).plus (constant 2)

theorem intercept_poly (a : Poly f) (b : Poly g) (u : Poly l) :
    Poly fun i => interceptCost (f i) (g i) (l i) :=
  let s := term_count_poly a
  let r := visit_poly s (crossing_poly a b u)
  (many_poly s r s).plus ((constant 24).times (s.plus (constant 1)))

end Forest

end Orienteering.Binary
