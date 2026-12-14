import Orienteering.BinaryWindowExecute

namespace Orienteering.Binary

namespace Windows
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series.Loops (composed)
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}

theorem precision_poly (par : Parameters) (pn : Poly n) (pk : Poly k) :
    Poly fun x => precision par (n x) (k x) :=
  let t := (constant (factor par.M par.F)).times (pn.plus (constant 1))
  let r := (constant par.C).plus pk
  let d := composed (Carve.Precision.factor_poly par.M
    (4*Growth.Completion.Restricted.Series.Loops.Regions.Search.budget par.M par.K par.C)) pn
  ((((needed_poly par pk).plus (t.plus r)).plus (r.plus d)).plus
    (composed (countAt_poly par) pn)).plus (composed (bookBound_poly par) pn)

theorem grid_poly (pw : Poly w) : Poly fun x => gridCost (w x) :=
  let a := timesCost_poly pw (constant 0)
  ((timesCost_poly pw a).plus (divideByCost_poly pw a)).plus
    (((constant 128).times (pw.plus (constant 1))).times (pw.plus (constant 1)))

theorem all_poly (par : Parameters) (pk : Poly k) (pw : Poly w) (pn : Poly n) (pm : Poly m) :
    Poly fun x => allCost par (k x) (w x) (n x) (m x) :=
  let t := composed (guesses_poly par.M par.U) pn
  let gs := (visit_poly t (issue_poly par pk pw)).plus ((constant 64).times (pm.plus (constant 1)))
  let a := many_poly pn gs t
  let b := many_poly pm a (pn.times t)
  ((composed (Growth.Completion.Restricted.Series.Loops.Regions.Search.cost_poly par.M par.U) pn).plus
    (many_poly pm b (pm.times (pn.times t)))).plus ((constant 8).times (pm.plus (constant 1)))

theorem exec_poly (par : Parameters) : Bivariate (execCost par) := by
  intro n k pn pk
  let pw := precision_poly par pn pk
  let pm := composed (stateBound_poly par) pn
  let a := ((grid_poly pw).plus (Queries.dispatch_bound par pn pw)).plus
    ((constant 8).times (pw.plus (constant 1)))
  exact ((all_poly par pk pw pn pm).plus a).plus
    ((constant 8).times ((pn.plus pm).plus (constant 1)))

end Windows

end Orienteering.Binary
