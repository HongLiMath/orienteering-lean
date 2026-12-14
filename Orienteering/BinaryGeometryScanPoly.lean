import Orienteering.BinaryGeometryPrepared

namespace Orienteering.Binary

namespace Geometry
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b c j t w n h i m l s p : Nat → Nat}

theorem outerWidth_poly (pk : Poly k) (pn : Poly n) :
    Poly fun x => outerWidth (k x) (n x) :=
  pn.plus ((constant 12).plus ((constant 131072).plus pk))

theorem outerCost_poly (pw : Poly w) (pj : Poly j) :
    Poly fun x => outerCost (w x) (j x) :=
  timesCost_poly pw (timesCost_poly pw (timesCost_poly pw pj))

theorem withinCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) :
    Poly fun x => withinCost (w x) (c x) (j x) :=
  cmpCost_poly pw pc (outerCost_poly pw pj)

theorem postCost_poly (pw : Poly w) (pc : Poly c) (pi : Poly i) (pj : Poly j) :
    Poly fun x => postCost (w x) (c x) (i x) (j x) :=
  (((nearCost_poly pw pi pj).plus (cmpCost_poly pw pc (timesCost_poly
    pw pj))).plus (withinCost_poly pw pc pj)).plus (constant 8)

theorem maskCost_poly (pw : Poly w) (pc : Poly c) (pi : Poly i) (pj : Poly j) (pm : Poly m) :
    Poly fun x => maskCost (w x) (c x) (i x) (j x) (m x) :=
  chooseCost_poly pm (postCost_poly pw pc pi pj)

theorem focusCost_poly (pc : Poly c) (pj : Poly j) :
    Poly fun x => focusCost (c x) (j x) :=
  (((pj.plus (constant 4)).plus (pj.plus (constant 4))).plus pc).plus (constant 4)

theorem projectCost_poly (pc : Poly c) (pj : Poly j) :
    Poly fun x => projectCost (c x) (j x) :=
  ((pj.plus (constant 4)).plus pc).plus (constant 4)

theorem reachCost_poly (pw : Poly w) (pc : Poly c) :
    Poly fun x => reachCost (w x) (c x) :=
  let pu := divideByCost_poly pw pc
  let pt := timesCost_poly pw pc
  sumCost_poly pw (sumCost_poly pw (sumCost_poly pw pu pu) pt) pt

theorem anyCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pm : Poly m) :
    Poly fun x => anyCost (w x) (c x) (j x) (m x) :=
  chooseCost_poly pm (cmpCost_poly pw pc pj)

theorem trimCost_poly (pw : Poly w) (pc : Poly c) (pi : Poly i) (pj : Poly j) (pm : Poly m) (pn : Poly n) :
    Poly fun x => trimCost (w x) (c x) (i x) (j x) (m x) (n x) :=
  (((withinCost_poly pw pc pj).plus (anyCost_poly pw pc (reachCost_poly
    pw pi) pm)).plus (anyCost_poly pw pc (divideByCost_poly pw
    pi) pn)).plus (constant 8)

theorem usableCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pt : Poly t) (pm : Poly m) :
    Poly fun x => usableCost (w x) (c x) (j x) (t x) (m x) :=
  maskCost_poly pw (focusCost_poly pc pj) (projectCost_poly pc pj) pt pm

theorem coordCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pt : Poly t) (pm : Poly m) :
    Poly fun x => coordCost (w x) (c x) (j x) (t x) (m x) :=
  projectCost_poly (projectCost_poly pc pj) (usableCost_poly pw pc pj pt pm)

theorem originalCost_poly (pi : Poly i) (pj : Poly j) :
    Poly fun x => originalCost (i x) (j x) :=
  ((pi.plus (constant 4)).plus (pj.plus (constant 4))).plus (constant 4)

theorem restoreCost_poly (pi : Poly i) (pj : Poly j) (pn : Poly n) :
    Poly fun x => restoreCost (i x) (j x) (n x) :=
  visit_poly pn ((originalCost_poly pi pj).plus (constant 4))

theorem rewardCost_poly (pc : Poly c) (pj : Poly j) (ph : Poly h) (pi : Poly i) :
    Poly fun x => rewardCost (c x) (j x) (h x) (i x) :=
  projectCost_poly (projectCost_poly (projectCost_poly pc pj) ph) pi

theorem tableCost_poly (pn : Poly n) (pc : Poly c) (pj : Poly j) :
    Poly fun x => tableCost (n x) (c x) (j x) :=
  ((visit_poly (pn.times pn) (pc.plus (constant 4))).plus (visit_poly
    pn (pj.plus (constant 4)))).plus (((constant 8).times (pn.plus
    (constant 1))).times (pn.plus (constant 1)))

theorem ownerCost_poly (pk : Poly k) :
    Poly fun x => ownerCost (k x) :=
  ((find_time_poly pk).plus (find_time_poly pk)).plus (constant 4)

theorem permitCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pm : Poly m) (pn : Poly n) :
    Poly fun x => permitCost (w x) (c x) (j x) (m x) (n x) :=
  (chooseCost_poly (pn.times pn) (chooseCost_poly pm (allowedCost_poly
    pw pc pj))).plus (((constant 8).times (pn.plus (constant 1))).times
    (pn.plus (constant 1)))

theorem sideCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) :
    Poly fun x => sideCost (w x) (c x) (j x) :=
  (bandCost_poly pw pc pj).plus ((constant 2).times (pw.plus (constant 1)))

theorem gapCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pn : Poly n) :
    Poly fun x => gapCost (w x) (c x) (j x) (n x) :=
  ((chooseCost_poly pn (sideCost_poly pw pc pj)).plus (chooseCost_poly
    pn (sideCost_poly pw pc pj))).plus (constant 8)
end Geometry

end Orienteering.Binary
