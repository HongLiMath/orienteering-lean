import Orienteering.BinaryEventPoly

namespace Orienteering.Binary

namespace Forest
open Bits Poly
variable {f g j n m H : Nat → Nat}


theorem elapse_poly (a : Poly f) (u : Poly g) : Poly fun i => elapseCost (f i) (g i) :=
  let c := add_poly (u.plus (constant 1))
  (((c.plus (constant 2)).plus c).plus ((constant 5).times (scan_poly a u))).plus (constant 12)

theorem coalesce_poly (a : Poly f) (u : Poly g) : Poly fun i => coalesceCost (f i) (g i) :=
  let l := scan_poly a u
  let c := ((add_poly (u.plus (constant 1))).plus ((constant 8).times l)).plus (constant 16)
  ((fill_poly a c).plus ((constant 6).times l)).plus (constant 12)

theorem update_poly (a : Poly f) (u : Poly g) : Poly fun i => updateCost (f i) (g i) :=
  ((fill_poly a (elapse_poly a u)).plus (coalesce_poly a u)).plus (constant 6)

theorem simulate_poly (a : Poly f) (u : Poly g) (l : Poly n) :
    Poly fun i => simulateCost (f i) (g i) (n i) :=
  (l.times (((next_poly a u).plus (update_poly a u)).plus (constant 12))).plus (constant 4)

theorem capacity_poly (a : Poly f) (u : Poly g) (v : Poly j) (l : Poly H) :
    Poly fun i => capacity (f i) (g i) (j i) (H i) :=
  let d := (((a.times a).plus a).plus (constant 1)).times (a.plus u)
  let h := (constant 2).times ((constant 5).times l)
  ((((d.plus v).plus h).plus a).plus l).plus (constant 4)

theorem produce_poly : Bivariate produceCost := by
  intro k j a b
  let l := (constant 3).times a
  have c := capacity_poly a (constant 0) b l
  have t := (fill_poly a (deposit_poly a b)).plus (simulate_poly a c l)
  exact t.plus ((constant 16).times (a.plus (constant 1)))

end Forest

end Orienteering.Binary
