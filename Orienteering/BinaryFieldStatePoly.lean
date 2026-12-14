import Orienteering.BinaryFieldStates

namespace Orienteering.Binary

namespace Fields
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}

open Landmarks (settingFor)
open Discount

theorem factor_poly (cfg : Landmarks.Config) : Poly cfg.factor :=
  (Landmarks.precision_poly (Landmark.all_poly cfg.n cfg.k)).plus (constant 1)

theorem capacity_poly (d e : Nat) : Bivariate (capacity d e) := by
  intro n k pn pk
  let c := settingFor d e 0
  let a := pn.plus (constant 1)
  let b := ((pk.plus (constant (d+1))).plus ((constant 12).times a)).plus ((constant 128).times a)
  let u := (b.plus (composed Accuracy.scale_poly pn)).plus (composed (factor_poly c) pn)
  exact ((u.plus (composed Accuracy.times_poly pn)).plus (composed c.ticks_poly pn)).plus (constant _)

theorem numbers_poly (pw : Poly w) : Poly fun i => numbersCost (w i) :=
  let a := timesCost_poly pw (constant 0)
  let b := divideByCost_poly pw (divideByCost_poly pw (constant 0))
  let m := pw.plus (constant 1)
  ((((a.plus b).plus a).plus (timesCost_poly pw a)).plus (divideByCost_poly pw a)).plus
    (((constant 64).times m).times m)

theorem states_poly (cfg : Landmarks.Config) : Bivariate (statesCost cfg) := by
  intro n k pn pk
  let a := extended_poly pk pn (composed cfg.ticks_poly pn) cfg.k
  let b := cutsCost_poly pk pn (composed Accuracy.times_poly pn)
  let m := ((Evaluation.space_poly pn).plus (composed cfg.new_poly pn)).plus (constant 1)
  exact (((border_time_poly pk).plus a).plus b).plus ((constant 8).times m)

end Fields

end Orienteering.Binary
