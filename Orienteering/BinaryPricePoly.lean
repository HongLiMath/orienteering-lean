import Orienteering.BinaryInterceptPoly

namespace Orienteering.Binary

namespace Forest
open Bits Poly
variable {f g j n m H : Nat → Nat}

open Growth
variable {l : Nat → Nat}

theorem narrow_poly (a : Poly l) (b : Poly m) (c : Poly n) :
    Poly fun i => narrowCost (l i) (m i) (n i) :=
  let d := less_poly (a.plus (constant 1))
  let v := ((d.plus d).plus b).plus (constant 10)
  (c.times (v.plus (constant 6))).plus (constant 2)

theorem probe_poly (a : Poly f) (b : Poly g) (u : Poly l) :
    Poly fun i => probeCost (f i) (g i) (l i) :=
  let z := inside_poly u
  let p := (constant 3).times a
  let d := execute_poly a b z p
  let c := intercept_poly a (capacity_poly a b z p) z
  ((((inner_poly u).plus d).plus d).plus c).plus (constant 12)

theorem refine_poly (a : Poly f) (b : Poly g) (u : Poly l) :
    Poly fun i => refineCost (f i) (g i) (l i) :=
  let s := term_count_poly a
  let c := narrow_poly u (ask_poly a b u) (s.times s)
  ((probe_poly a b u).plus c).plus (constant 6)

theorem locate_poly (a : Poly f) (b : Poly g) (u : Poly l) :
    Poly fun i => locateCost (f i) (g i) (l i) :=
  let s := (constant 3).times a
  let r := (s.times ((refine_poly a b u).plus (constant 6))).plus (constant 4)
  let d := ((inner_poly u).plus (ask_poly a b (inside_poly u))).plus (constant 6)
  (r.plus d).plus ((constant 8).times (a.plus (constant 1)))

theorem search_bits_poly (a : Poly f) (b : Poly g) (u : Poly j) :
    Poly fun i => searchBits (f i) (g i) (j i) :=
  let d := (((a.times a).plus a).plus (constant 1)).times (a.plus b)
  let r := ((constant 5).times ((constant 3).times a)).plus (constant 4)
  let c := d.plus ((constant 2).times r)
  u.plus (c.plus c)

theorem switch_poly (a : Poly f) (b : Poly g) (u : Poly j) :
    Poly fun i => switchCost (f i) (g i) (j i) :=
  let t := ask_poly a b u
  let d := locate_poly a b (search_bits_poly a b u)
  ((t.plus t).plus d).plus (constant 12)

end Forest

end Orienteering.Binary
