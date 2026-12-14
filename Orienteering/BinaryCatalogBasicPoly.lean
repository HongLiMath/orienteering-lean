import Orienteering.BinaryCatalogRun

namespace Orienteering.Binary

namespace Catalog
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series.Loops (composed)
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}

theorem sampleCount_poly (pk : Poly k) :
    Poly fun i => sampleCount (k i) :=
  ((composed Param.grid_poly) pk).plus ((composed Param.grid_poly) pk)

theorem sampleWidth_poly (pk : Poly k) :
    Poly fun i => sampleWidth (k i) :=
  ((pk.plus pk).plus (constant 1)).plus (constant 2)

theorem midpointCost_poly (pk : Poly k) :
    Poly fun i => midpointCost (k i) :=
  divideByCost_poly (sampleWidth_poly pk) (Geometry.sumCost_poly
    (sampleWidth_poly pk) (constant 0) (constant 0))

theorem pricesCost_poly (pk : Poly k) :
    Poly fun i => pricesCost (k i) :=
  ((Forest.grid_poly pk).plus (visit_poly ((composed Param.grid_poly)
    pk) (midpointCost_poly (Forest.grid_width_poly pk)))).plus
    ((constant 16).times (((composed Param.grid_poly) pk).plus
    (constant 1)))

theorem blockCost_poly (pk : Poly k) (pb : Poly b) (pj : Poly j) :
    Poly fun i => blockCost (k i) (b i) (j i) :=
  Geometry.chooseCost_poly pk (Forest.ask_poly pk pb pj)

theorem blocksCost_poly (pk : Poly k) (pb : Poly b) (pj : Poly j) :
    Poly fun i => blocksCost (k i) (b i) (j i) :=
  visit_poly pk (blockCost_poly pk pb pj)

theorem priceCost_poly (pk : Poly k) (pj : Poly j) :
    Poly fun i => priceCost (k i) (j i) :=
  ((Forest.moment_price_poly pk).plus (many_poly (pk.plus (constant 1))
    (blocksCost_poly pk (pk.plus pk) pj) pk)).plus (constant 4)

theorem catalogCost_poly (pk : Poly k) :
    Poly fun i => catalogCost (k i) :=
  ((pricesCost_poly pk).plus (many_poly (sampleCount_poly pk)
    (priceCost_poly pk (sampleWidth_poly (Forest.grid_width_poly
    pk))) ((pk.plus (constant 1)).times pk))).plus (constant 4)

theorem farCost_poly (pk : Poly k) :
    Poly fun i => farCost (k i) :=
  ((cmpCost_poly pk (constant 0) (read_poly pk)).plus (cmpCost_poly
    pk (constant 0) (read_poly pk))).plus (constant 4)

theorem muteCost_poly (pk : Poly k) :
    Poly fun i => muteCost (k i) :=
  Geometry.tableCost_poly pk (read_poly pk) (Geometry.projectCost_poly
    (read_poly pk) (farCost_poly pk))

theorem endCost_poly (pk : Poly k) (pw : Poly w) (pm : Poly m) :
    Poly fun i => endCost (k i) (w i) (m i) :=
  ((cmpCost_poly pw (read_poly pk) (constant 0)).plus (Geometry.chooseCost_poly
    pm (allowedCost_poly pw (read_poly pk) (constant 0)))).plus
    (constant 4)

theorem frontWidth_poly (pk : Poly k) :
    Poly fun i => frontWidth (k i) :=
  (((((constant 2).plus ((pk.plus pk).plus (constant 1))).plus
    pk).plus (constant 1)).plus ((constant 4).plus pk)).plus (Geometry.bandWidth_poly
    pk)

theorem middleCost_poly (pk : Poly k) :
    Poly fun i => middleCost (k i) :=
  let pw := frontWidth_poly pk
  let pc := read_poly pk
  let pj := Geometry.sumCost_poly pw (timesCost_poly pw (Geometry.sumCost_poly pw pc pc)) (constant 0)
  let pt := timesCost_poly pw pc
  ((cmpCost_poly pw pj pt).plus (cmpCost_poly pw pt pj)).plus (constant 4)

theorem whichCost_poly (pk : Poly k) (pb : Poly b) (pm : Poly m) :
    Poly fun i => whichCost (k i) (b i) (m i) :=
  let pt := endCost_poly pk (frontWidth_poly pk) pm
  (((((pt.plus pt).plus (middleCost_poly pk)).plus (find_time_poly
    pb)).plus (find_time_poly pb)).plus (left_time_poly pk)).plus
    (constant 12)

theorem frontCost_poly (pk : Poly k) (pb : Poly b) (pm : Poly m) :
    Poly fun i => frontCost (k i) (b i) (m i) :=
  (Geometry.chooseCost_poly pk (whichCost_poly pk pb pm)).plus (constant 4)

end Catalog

end Orienteering.Binary
