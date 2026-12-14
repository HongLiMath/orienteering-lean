import Orienteering.BinaryDispatchBook

namespace Orienteering.Binary

namespace Queries
open Bits Growth Poly
open Growth.Param
open Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation (leftRings rightRings)
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b c N n i m t j H R h w l : Nat → Nat}

theorem comparisons_poly (pk : Poly k) : Poly fun i=>comparisons (k i) :=
  ((constant 16).times (pk.plus (constant 1))).times ((pk.times pk).plus (constant 1))

theorem one_poly (par : Parameters) (pk : Poly k) (pl : Poly l) :
    Poly fun i => oneCost par (k i) i (l i) :=
  let room : Poly (Evaluation.moveRoom par) :=
    Evaluation.motion_poly (constant (Evaluation.tasks par)) (constant (Evaluation.windowsAt par))
      (constant (Evaluation.windowsAt par))
  let v := Reserves.candidates_poly pk (Poly.input.plus (constant par.M)) room
    (Evaluation.test_price_poly par) (countAt_poly par) pk pl (leftRings par) (rightRings par)
  (comparisons_poly pk).times (v.plus (constant (8*(par.M+1))))

theorem all_poly (par : Parameters) (pk : Poly k) :
    Poly fun i => allCost par (k i) i :=
  many_poly (composed Param.grid_poly pk) (one_poly par pk (Forest.grid_width_poly pk))
    (Evaluation.pair_budget_poly par)

theorem raw_poly (par : Parameters) (pk : Poly k) :
    Poly fun i => rawCost par (k i) i :=
  ((Movement.grid_poly par pk Poly.input).plus (all_poly par pk)).plus (constant 6)

theorem number_poly (par : Parameters) (pk : Poly k) :
    Poly fun i => number par (k i) i :=
  Evaluation.repeated_poly (composed Param.grid_poly pk) (Evaluation.pair_budget_poly par)

theorem send_poly (par : Parameters) (pk : Poly k) :
    Poly fun i => sendCost par (k i) i :=
  let v := (comparisons_poly pk).times ((Evaluation.trace_poly par).plus (constant 1))
  ((raw_poly par pk).plus (visit_poly (number_poly par pk) v)).plus (constant 6)

theorem dispatch_poly (par : Parameters) (pk : Poly k) :
    Poly fun i => dispatchCost par (k i) i :=
  (many_poly pk (send_poly par pk) (number_poly par pk)).plus
    ((constant 12).times (pk.plus (constant 1)))

end Queries

end Orienteering.Binary
