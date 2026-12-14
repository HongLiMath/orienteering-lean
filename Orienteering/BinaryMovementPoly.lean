import Orienteering.BinaryBundle

namespace Orienteering.Binary

namespace Movement
open Bits Growth Flow Poly
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (tasks windowsAt areaTest)
variable {k b c N n i m t j H R : Nat → Nat}

theorem request_poly (par : Parameters) (a : Poly k) (s : Poly b) (z : Poly c) (d : Poly N) :
    Poly fun i => requestCost par (k i) (b i) (c i) (N i) :=
  let f := ((constant 4).times (a.plus (constant 1))).times (composed (Evaluation.motion_cost_poly par) d)
  let w := (((constant 2).times d).times (composed (countAt_poly par) d)).plus (constant 1)
  let y := zone_poly a s z d (constant (tasks par)) (d.plus (constant 1)) w
  f.plus ((constant (windowsAt par)).times ((y.plus y).plus (constant 6)))

theorem bundle_poly (par : Parameters) (a : Poly k) (s : Poly b) (z : Poly c) (d : Poly N) :
    Poly fun i => bundleCost par (k i) (b i) (c i) (N i) :=
  let v := Forest.produce_poly a s
  (((v.plus v).plus (constant 6)).plus (request_poly par a s z d)).plus (constant 6)

theorem grid_poly (par : Parameters) (a : Poly k) (d : Poly N) :
    Poly fun i => gridCost par (k i) (N i) :=
  let t := bundle_poly par a (Forest.grid_width_poly a) a d
  ((composed Forest.pairs_poly a).plus (visit_poly (composed Param.grid_poly a) t)).plus (constant 6)
end Movement

end Orienteering.Binary
