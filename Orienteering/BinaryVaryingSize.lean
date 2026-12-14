import Orienteering.BinaryLoadedDispatch

namespace Orienteering.Binary

namespace Queries
open Bits Growth Poly
open Growth.Param
open Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation (leftRings rightRings)
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b c N n i m t j H R h w l : Nat → Nat}

theorem room_bound (par : Parameters) (pN : Poly N) (pb : Poly b) (pl : Poly l) :
    Poly fun i => room par (N i) (b i) (l i) :=
  ((((pN.plus pl).plus (book_bits_poly par pN pb pl)).plus
    (composed (bookBound_poly par) pN)).plus (composed (countAt_poly par) pN))

theorem ring_bound (par : Parameters) (pN : Poly N) (pk : Poly k) (pc : Poly c) (K : Nat) :
    Poly fun i => Reserves.closeCost (N i) (k i) (k i) (c i) (Evaluation.testPrice par (N i)) K :=
  let v := Evaluation.test_price_poly par
  let q := composed v pN
  (Mixing.overhead_poly pk pc q).times (((Reserves.slicesCost_poly pk pk pc q).plus
    (composed (Evaluation.close_poly v K) pN)).plus (constant 4))

theorem one_bound (par : Parameters) (pN : Poly N) (pk : Poly k) (pl : Poly l) :
    Poly fun i => oneCost par (k i) (N i) (l i) :=
  let pc := Forest.capacity_poly pk (constant 0) pl ((constant 3).times pk)
  let j := Evaluation.test_price_poly par
  let pm := countAt_poly par
  let pr : Poly (Evaluation.moveRoom par) :=
    Evaluation.motion_poly (constant (Evaluation.tasks par)) (constant (Evaluation.windowsAt par))
      (constant (Evaluation.windowsAt par))
  let small := (ring_bound par pN pk pc (leftRings par)).plus (constant 2)
  let large := ring_bound par pN pk pc (rightRings par)
  let choices := composed (Discount.Reserve.fixed_power (rightRings par)) pN
  let bank := (large.plus large).plus ((constant 4).times (choices.plus (constant 1)))
  let space := Mixing.room_poly (Poly.input.plus (constant par.M)) pr j pm
    (leftRings par) (rightRings par)
  let menus := Mixing.menusCost_poly pk (composed space pN) pc (composed pm pN) pk (composed j pN)
  let all := (((small.plus small).plus bank).plus menus).plus (constant 12)
  (comparisons_poly pk).times (all.plus (constant (8*(par.M+1))))

end Queries

end Orienteering.Binary
