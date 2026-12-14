import Orienteering.BinaryInstruction
import Orienteering.Asymptotics

namespace Orienteering.Binary


open Poly
variable {f : Nat → Nat}

theorem linear_poly (p : Poly f) : Poly fun i => linear (f i) :=
  ((constant 16).times p).plus (constant 2)

theorem product_poly (p : Poly f) : Poly fun i => productCost (f i) :=
  (p.times ((linear_poly (p.plus p)).plus (constant 8))).plus (constant 1)

theorem division_poly (p : Poly f) : Poly fun i => divisionCost (f i) :=
  (p.times ((linear_poly (p.plus (constant 1))).plus (constant 12))).plus (constant 1)

theorem gcd_step_poly (p : Poly f) : Poly fun i => gcdStep (f i) :=
  ((linear_poly p).plus (division_poly p)).plus (constant 8)

theorem reduce_poly (p : Poly f) : Poly fun i => reduceCost (f i) :=
  let q := (((constant 2).times p).plus (constant 1)).times (gcd_step_poly p)
  let r := division_poly p
  (((q.plus (constant 1)).plus r).plus r).plus (constant 12)

theorem cross_poly (p : Poly f) : Poly fun i => crossCost (f i) :=
  let t := (product_poly p).plus (constant 4)
  let u := ((constant 3).times (linear_poly (p.plus p))).plus (constant 8)
  ((t.plus t).plus u).plus (constant 6)

theorem add_poly (p : Poly f) : Poly fun i => addCost (f i) :=
  (((cross_poly p).plus (product_poly p)).plus
    (reduce_poly ((p.plus p).plus (constant 1)))).plus (constant 8)

theorem mul_poly (p : Poly f) : Poly fun i => mulCost (f i) :=
  let r := product_poly p
  (((r.plus (constant 4)).plus r).plus (reduce_poly (p.plus p))).plus (constant 8)

theorem less_poly (p : Poly f) : Poly fun i => lessCost (f i) :=
  let q := (p.plus p).plus (constant 1)
  ((cross_poly p).plus ((linear_poly q).plus (constant 2))).plus (constant 4)

theorem cost_poly (p : Poly f) : Poly fun i => cost (f i) :=
  ((((add_poly p).plus (mul_poly p)).plus (linear_poly p)).plus
    ((constant 2).times (less_poly p))).plus (constant 32)

end Orienteering.Binary
