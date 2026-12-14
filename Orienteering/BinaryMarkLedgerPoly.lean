import Orienteering.BinaryMarkLedger

namespace Orienteering.Binary

namespace Marks
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}

theorem incidentCost_poly (pk : Poly k) :
    Poly fun i => incidentCost (k i) :=
  ((find_time_poly pk).plus (find_time_poly pk)).plus (constant 4)

theorem creditCost_poly (pk : Poly k) (pb : Poly b) (pm : Poly m) :
    Poly fun i => creditCost (k i) (b i) (m i) :=
  ((Geometry.chooseCost_poly pm (incidentCost_poly pk)).plus
    (timesCost_poly ((constant 2).plus pb) (constant 0))).plus
    (constant 4)

theorem savedCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => savedCost (k i) (b i) (n i) (m i) :=
  Flow.sum_poly ((((constant 2).plus pb).plus (constant 1)).times pn) pn (creditCost_poly pk pb pm)

theorem travelCost_poly (pk : Poly k) (pm : Poly m) :
    Poly fun i => travelCost (k i) (m i) :=
  Flow.sum_poly ((pk.plus (constant 1)).times pm) pm (read_poly pk)

theorem profitWidth_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => profitWidth (k i) (b i) (n i) (m i) :=
  (((constant 2).plus ((((constant 2).plus pb).plus (constant 1)).times
    pn)).plus ((pk.plus (constant 1)).times pm)).plus (constant 1)

theorem profitCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => profitCost (k i) (b i) (n i) (m i) :=
  let pw := profitWidth_poly pk pb pn pm
  Geometry.sumCost_poly pw (timesCost_poly pw (savedCost_poly pk pb pn pm)) (travelCost_poly pk pm)

theorem excludeCost_poly (pk : Poly k) (pn : Poly n) (pm : Poly m) :
    Poly fun i => excludeCost (k i) (n i) (m i) :=
  Geometry.chooseCost_poly pn ((Geometry.chooseCost_poly pm
    (incidentCost_poly pk)).plus (constant 2))

theorem billWidth_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) :
    Poly fun i => billWidth (k i) (b i) (n i) :=
  (((pk.plus (constant 1)).times pk).plus ((((constant 2).plus
    pb).plus (constant 1)).times pn)).plus (constant 1)

theorem billCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => billCost (k i) (b i) (n i) (m i) :=
  ((excludeCost_poly pk pn pm).plus (Geometry.sumCost_poly
    (billWidth_poly pk pb pn) (travelCost_poly pk pk) (savedCost_poly
    pk pb pn pk))).plus (constant 6)

theorem keepWidth_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) :
    Poly fun i => keepWidth (k i) (b i) (n i) :=
  ((constant 6).plus (billWidth_poly pk pb pn)).plus pk

theorem keepCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => keepCost (k i) (b i) (n i) (m i) :=
  let pw := keepWidth_poly pk pb pn
  (cmpCost_poly pw (timesCost_poly pw (billCost_poly pk pb pn pm)) (read_poly pk)).plus (constant 4)

theorem weightWidth_poly (pk : Poly k) (pb : Poly b) :
    Poly fun i => weightWidth (k i) (b i) :=
  Forest.capacity_poly pk (constant 0) pb ((constant 3).times pk)

theorem chargesCost_poly (pk : Poly k) (pb : Poly b) :
    Poly fun i => chargesCost (k i) (b i) :=
  (((region_poly pk (constant 0)).plus (Forest.produce_poly
    pk pb)).plus (Flow.blocks_poly pk (weightWidth_poly pk pb)
    (constant 0))).plus (constant 10)

theorem entryCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => entryCost (k i) (b i) (n i) (m i) :=
  ((trial_poly pk pb pn pm).plus (keepCost_poly pk (weightWidth_poly
    pk pb) (Flow.room_poly pk) pm)).plus ((constant 8).times (pm.plus
    (constant 1)))

end Marks

end Orienteering.Binary
