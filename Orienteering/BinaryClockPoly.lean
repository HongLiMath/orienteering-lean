import Orienteering.BinaryClockAsk

namespace Orienteering.Binary

namespace Forest
open Bits Poly
variable {f g j n m H : Nat → Nat}


theorem tick_poly (a : Poly f) (u : Poly g) : Poly fun i => tickCost (f i) (g i) :=
  let c := (less_poly (u.plus (constant 1))).plus (constant 2)
  let r := (add_poly (u.plus (constant 1))).plus (constant 2)
  ((((next_poly a u).plus c).plus (update_poly a u)).plus r).plus (constant 12)

theorem replay_poly (a : Poly f) (u : Poly g) (l : Poly n) :
    Poly fun i => replayCost (f i) (g i) (n i) :=
  (l.times ((tick_poly a u).plus (constant 6))).plus (constant 4)

theorem execute_poly (a : Poly f) (u : Poly g) (v : Poly j) (l : Poly H) :
    Poly fun i => executeCost (f i) (g i) (j i) (H i) :=
  let c := capacity_poly a u v l
  let t := (fill_poly a (deposit_poly a v)).plus (replay_poly a c l)
  t.plus ((constant 16).times ((a.plus l).plus (constant 1)))

theorem ask_poly (a : Poly f) (u : Poly g) (v : Poly j) :
    Poly fun i => askCost (f i) (g i) (j i) :=
  let l := (constant 3).times a
  let t := (constant 4).times (scan_poly a (capacity_poly a u v l))
  ((execute_poly a u v l).plus t).plus ((constant 12).times (a.plus (constant 1)))

end Forest

end Orienteering.Binary
