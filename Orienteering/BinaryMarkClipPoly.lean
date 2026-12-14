import Orienteering.BinaryMarkPivot

namespace Orienteering.Binary

namespace Marks
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}

theorem edgeCost_poly (pk : Poly k) (pw : Poly w) :
    Poly fun i => edgeCost (k i) (w i) :=
  ((cmpCost_poly pw (constant 0) (read_poly pk)).plus (Geometry.sumCost_poly
    pw (constant 0) (read_poly pk))).plus (constant 8)

theorem tripCost_poly (pk : Poly k) (pm : Poly m) (pw : Poly w) :
    Poly fun i => tripCost (k i) (m i) (w i) :=
  ((((cmpCost_poly pw (constant 0) (travelCost_poly pk pm)).plus
    (Geometry.sumCost_poly pw (constant 0) (travelCost_poly pk
    pm))).plus ((pm.times (edgeCost_poly pk (pw.plus (pm.times
    (pk.plus (constant 1)))))).plus (constant 1))).plus ((constant 12).times
    (pm.plus (constant 1)))).plus (constant 6)

theorem assessWidth_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) (pj : Poly j) :
    Poly fun i => assessWidth (k i) (b i) (n i) (m i) (j i) :=
  ((pj.plus (constant 5000)).plus (profitWidth_poly pk pb pn
    pm)).plus ((pk.plus (constant 1)).times pm)

theorem assessCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) (pj : Poly j) :
    Poly fun i => assessCost (k i) (b i) (n i) (m i) (j i) :=
  let pw := assessWidth_poly pk pb pn pm pj
  let pc := profitCost_poly pk pb pn pm
  (((((pm.times (tripCost_poly pk pm (pj.plus (pm.times (((pk.plus
    (constant 1)).times pm).plus (constant 1)))))).plus (constant 1)).plus
    (cmpCost_poly pw (constant 0) (travelCost_poly pk pm))).plus
    (cmpCost_poly pw (constant 0) (timesCost_poly pw pc))).plus
    (cmpCost_poly pw (constant 0) pc)).plus ((constant 32).times
    (pm.plus (constant 1)))

theorem cutCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) (pj : Poly j) :
    Poly fun i => cutCost (k i) (b i) (n i) (m i) (j i) :=
  (assessCost_poly pk pb pn pm pj).plus ((constant 16).times (pm.plus (constant 1)))

theorem clipCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pj : Poly j) (ph : Poly h) :
    Poly fun i => clipCost (k i) (b i) (n i) (j i) (h i) :=
  ((Geometry.chooseCost_poly pn ((Geometry.chooseCost_poly
    pk (find_time_poly pk)).plus (constant 2))).plus ((ph.times
    (cutCost_poly pk pb pn ((constant 4).times ph) pj)).plus (constant 1))).plus
    ((constant 16).times (ph.plus (constant 1)))

theorem pivotCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pj : Poly j) (ph : Poly h) :
    Poly fun i => pivotCost (k i) (b i) (n i) (j i) (h i) :=
  let pw := ((constant 100).plus pj).plus (profitWidth_poly pk pb pn ((constant 4).times ph))
  (((timesCost_poly ((constant 10000).plus pj) (constant 0)).plus
    (clipCost_poly pk pb pn ((constant 10000).plus pj) ph)).plus
    (cmpCost_poly pw (timesCost_poly pw (constant 0)) (scoreCost_poly
    pk pb pn ((constant 4).times ph)))).plus (constant 10)

end Marks

end Orienteering.Binary
