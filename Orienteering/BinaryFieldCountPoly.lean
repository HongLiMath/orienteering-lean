import Orienteering.BinaryFieldExtended

namespace Orienteering.Binary

namespace Fields
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}
theorem flags_poly (pn : Poly n) (pm : Poly m) : Poly fun i => flagBound (n i) (m i) :=
  let a := (pn.plus pm).plus (constant 2)
  ((constant 2).times (composed Param.grid_poly a)).times ((pm.plus (constant 1)).times pn)

theorem testWidth_poly (pk : Poly k) :
    Poly fun i => testWidth (k i) :=
  (((pk.plus pk).plus (constant 1)).plus ((constant 104).plus pk)).plus (constant 1)

theorem insideCost_poly (pk : Poly k) :
    Poly fun i => insideCost (k i) :=
  let pw := testWidth_poly pk
  let pc := read_poly pk
  let pj := Geometry.sumCost_poly pw pc (timesCost_poly pw (constant 0))
  ((cmpCost_poly pw pj pc).plus (cmpCost_poly pw pc pj)).plus (constant 12)

theorem nearbyCost_poly (pk : Poly k) :
    Poly fun i => nearbyCost (k i) :=
  let pw := testWidth_poly pk
  let pc := cmpCost_poly pw (read_poly pk) (timesCost_poly pw (constant 0))
  (pc.plus pc).plus (constant 4)

theorem availableCost_poly (pk : Poly k) :
    Poly fun i => availableCost (k i) :=
  ((((insideCost_poly pk).plus (nearbyCost_poly pk)).plus (find_time_poly
    pk)).plus (find_time_poly pk)).plus (constant 8)

theorem withinCost_poly (pk : Poly k) :
    Poly fun i => withinCost (k i) :=
  cmpCost_poly pk (read_poly pk) (constant 0)

theorem adjustCost_poly (pk : Poly k) (pc : Poly c) :
    Poly fun i => adjustCost (k i) (c i) :=
  Geometry.tableCost_poly pk (read_poly pk) (Geometry.projectCost_poly (read_poly pk) pc)

theorem projectCost_poly (pk : Poly k) (pc : Poly c) :
    Poly fun i => projectCost (k i) (c i) :=
  Geometry.tableCost_poly pk (Geometry.focusCost_poly (read_poly
    pk) pc) (Geometry.projectCost_poly (read_poly pk) pc)

theorem croppedCost_poly (pk : Poly k) (pc : Poly c) :
    Poly fun i => croppedCost (k i) (c i) :=
  ((projectCost_poly pk (withinCost_poly pk)).plus (adjustCost_poly pk pc)).plus (constant 8)

theorem keepCost_poly (pk : Poly k) :
    Poly fun i => keepCost (k i) :=
  let pw := testWidth_poly pk
  let pc := read_poly pk
  let pj := Geometry.sumCost_poly pw (Geometry.sumCost_poly pw pc pc) (timesCost_poly pw (constant 0))
  let pt := cmpCost_poly pw (timesCost_poly pw pc) pj
  (((pt.plus pt).plus (find_time_poly pk)).plus (find_time_poly pk)).plus (constant 8)

theorem frontCost_poly (pk : Poly k) :
    Poly fun i => frontCost (k i) :=
  (Geometry.chooseCost_poly pk (keepCost_poly pk)).plus (constant 4)

theorem allCost_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => allCost (k i) (n i) :=
  many_poly pn (visit_poly pn (frontCost_poly pk)) pn

theorem frontsCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) :
    Poly fun i => frontsCost (k i) (n i) (b i) :=
  many_poly pb (allCost_poly pk pn) (pn.times pn)

theorem probeCost_poly (pk : Poly k) (pn : Poly n) (pm : Poly m) :
    Poly fun i => probeCost (k i) (n i) (m i) :=
  ((Catalog.catalogCost_poly pk).plus (frontsCost_poly pk pn (flags_poly pn pm))).plus (constant 12)

theorem plainCost_poly (pk : Poly k) (pn : Poly n) (pm : Poly m) :
    Poly fun i => plainCost (k i) (n i) (m i) :=
  ((croppedCost_poly pk (insideCost_poly pk)).plus (probeCost_poly pk pn pm)).plus (constant 8)

theorem cutsCost_poly (pk : Poly k) (pn : Poly n) (pm : Poly m) :
    Poly fun i => cutsCost (k i) (n i) (m i) :=
  let px := (flags_poly pn pm).times (pn.times pn)
  many_poly pn (many_poly pn (plainCost_poly pk pn pm) px) (pn.times px)

theorem screenTestCost_poly (pk : Poly k) :
    Poly fun i => screenTestCost (k i) :=
  let pw := testWidth_poly pk
  (((cmpCost_poly pw (timesCost_poly pw (constant 0)) (read_poly
    pk)).plus (Geometry.chooseCost_poly (constant 418) (withinCost_poly
    pk))).plus (withinCost_poly pk)).plus (constant 8)

theorem screenCost_poly (pk : Poly k) :
    Poly fun i => screenCost (k i) :=
  projectCost_poly pk (screenTestCost_poly pk)

theorem interiorCost_poly (pk : Poly k) :
    Poly fun i => interiorCost (k i) :=
  ((adjustCost_poly pk (insideCost_poly pk)).plus (screenCost_poly pk)).plus (constant 6)

theorem markedCost_poly (pk : Poly k) (pn : Poly n) (pm : Poly m) :
    Poly fun i => markedCost (k i) (n i) (m i) :=
  ((interiorCost_poly pk).plus (probeCost_poly pk pn pm)).plus
    ((constant 16).times (pk.plus (constant 1)))

theorem extended_poly (pk : Poly k) (pn : Poly n) (pm : Poly m) (j : Nat) :
    Poly fun i => extendedCost (k i) (n i) (m i) j :=
  let x := (flags_poly pn pm).times (pn.times pn)
  let y := composed (Landmarks.Config.guess_poly j) pn
  let f := many_poly y (markedCost_poly pk pn pm) x
  ((composed (Evaluation.guess_work_poly j) pn).plus
    (many_poly pn (many_poly pn f (y.times x)) (pn.times (y.times x)))).plus (constant 8)

end Fields

end Orienteering.Binary
