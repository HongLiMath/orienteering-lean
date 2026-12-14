import Orienteering.BinaryPlainExecute

namespace Orienteering.Binary

namespace Plain
open Bits Poly Growth
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}

theorem pair_poly (pn : Poly n) (pk : Poly k) (pb : Poly b) :
    Poly fun i => pairCost (n i) (k i) (b i) (Accuracy.times (n i)) :=
  let pc := Forest.capacity_poly pk (constant 0) pb ((constant 3).times pk)
  let j := constant 64
  let pm := Accuracy.times_poly
  let small := (Mixing.overhead_poly pk pc j).times (((Reserves.slicesCost_poly pk pk pc j).plus
    (composed (Evaluation.close_poly j 1) pn)).plus (constant 4))
  let large := (Mixing.overhead_poly pk pc j).times (((Reserves.slicesCost_poly pk pk pc j).plus
    (composed (Evaluation.close_poly j 4) pn)).plus (constant 4))
  let choices := composed (Discount.Reserve.fixed_power 4) pn
  let bank := (large.plus large).plus ((constant 4).times (choices.plus (constant 1)))
  let space := Mixing.room_poly (constant 1) (constant 0) j pm 1 4
  let menus := Mixing.menusCost_poly pk (composed space pn) pc (composed pm pn) pk j
  let pool := small.plus (constant 2)
  let candidates := (((pool.plus pool).plus bank).plus menus).plus (constant 12)
  let a := Forest.produce_poly pk pb
  (((a.plus a).plus (constant 6)).plus candidates).plus (constant 8)

theorem dispatch_poly (pn : Poly n) (pk : Poly k) :
    Poly fun i => dispatchCost (n i) (k i) (Accuracy.times (n i)) :=
  let g := composed Param.grid_poly pk
  let z := composed (Evaluation.use_poly (constant 1) (constant 0)
    (constant 64) Accuracy.times_poly 1 4) pn
  let rc := many_poly g (pair_poly pn pk (Forest.grid_width_poly pk)) z
  let m := Evaluation.repeated_poly g z
  let v := (Queries.comparisons_poly pk).times ((composed Evaluation.plain_size_poly pn).plus (constant 1))
  let send := (rc.plus (visit_poly m v)).plus (constant 6)
  ((composed Forest.pairs_poly pk).plus (many_poly pk send m)).plus
    ((constant 16).times (pk.plus (constant 1)))

theorem items_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) :
    Poly fun i => itemsCost (k i) (n i) (b i) :=
  let c := Fields.croppedCost_poly pk (Fields.availableCost_poly pk)
  let a := Geometry.chooseCost_poly pk (Fields.withinCost_poly pk)
  let x := (c.plus a).plus ((constant 64).times ((pb.plus pk).plus (constant 1)))
  let z := visit_poly pn x
  (many_poly pb (many_poly pb z pn) (pb.times pn)).plus ((constant 32).times (pb.plus (constant 1)))

theorem execute_poly (cfg : Landmarks.Config) : Bivariate (executeCost cfg) := by
  intro n k pn pk
  let w := (pk.plus (composed cfg.local_poly pn)).plus (constant 2)
  let x := items_poly w pn ((composed cfg.port_poly pn).plus (constant 2))
  exact (x.plus (dispatch_poly pn w)).plus ((constant 16).times (w.plus (constant 1)))

end Plain

end Orienteering.Binary
