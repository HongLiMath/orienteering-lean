import Orienteering.BinaryCatalogBasicPoly

namespace Orienteering.Binary

namespace Catalog
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series.Loops (composed)
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}
theorem inner_poly (par : Parameters) (pk : Poly k) (pw : Poly w) :
    Poly fun x => innerCost par (k x) (w x) :=
  let r := visit_poly pk (left_time_poly pk)
  let a := Geometry.makeCost_poly pw pk (Geometry.filterCost_poly par pk pw)
    (Geometry.ownerCost_poly pk) (constant 0) (2*par.M)
  (((r.plus r).plus a).plus (muteCost_poly pw)).plus (constant 8)

theorem scan_poly (par : Parameters) (pk : Poly k) (pn : Poly n) :
    Poly fun x => scanCost par (k x) (n x) :=
  let pw := Windows.precision_poly par pn pk
  let a := Geometry.chooseCost_poly pk (Geometry.ownerCost_poly ((pk.plus (constant par.M)).plus (constant par.U)))
  (((a.plus (inner_poly par pk pw)).plus (Windows.grid_poly pw)).plus (catalogCost_poly pw)).plus (constant 16)

theorem scans_cost_poly (par : Parameters) (pk : Poly k) (pn : Poly n) :
    Poly fun i => scansCost par (k i) (n i) :=
  let x := composed (guesses_poly par.M par.U) pn
  let u := (constant 2).plus ((pn.times pn).times (constant 2))
  let t := composed (scanBound_poly par) pn
  let a := many_poly x (scan_poly par pk pn) t
  let b := many_poly u a (x.times t)
  let c := many_poly u b (u.times (x.times t))
  let e := composed (Growth.Completion.Restricted.Series.Loops.Regions.Search.cost_poly par.M par.U) pn
  (e.plus (many_poly (pn.times pn) c (u.times (u.times (x.times t))))).plus
    ((constant 48).times (u.plus (constant 1)))

open Refine Discount.Carve.Band.Boundary.Generate

theorem extra_poly (par : Parameters) (pk : Poly k) (pn : Poly n) :
    Poly fun i => extraCost par (k i) (n i) :=
  let m := 2*par.M
  let w := Windows.precision_poly par pn pk
  let c := composed (scans_poly par) pn
  let f := many_poly (Refine.list_poly pn m) (visit_poly c (frontCost_poly pk w (constant m))) c
  (((scans_cost_poly par pk pn).plus (word_poly pn m)).plus
    (many_poly (pn.times pn) f ((Refine.list_poly pn m).times c))).plus
    ((constant 24).times (((pn.times pn).plus pn).plus (constant 1)))

theorem ports_poly (par : Parameters) (pk : Poly k) (pn : Poly n) :
    Poly fun i => portsCost par (k i) (n i) :=
  let u := (constant 2).plus ((pn.times pn).times (constant 2))
  ((border_time_poly pk).plus (extra_poly par pk pn)).plus ((constant 8).times (u.plus (constant 1)))

theorem run_poly (par : Parameters) : Bivariate (runCost par) := by
  intro n k pn pk
  exact ((ports_poly par pk pn).plus (Windows.exec_poly par pn pk)).plus (constant 6)

end Catalog

end Orienteering.Binary
