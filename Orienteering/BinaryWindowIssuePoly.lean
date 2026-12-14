import Orienteering.BinaryWindowIssue

namespace Orienteering.Binary

namespace Windows
open Bits Poly Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}

theorem insideCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) :
    Poly fun x => insideCost (w x) (c x) (j x) :=
  cmpCost_poly pw pc (timesCost_poly pw pj)

theorem ballCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pm : Poly m) :
    Poly fun x => ballCost (w x) (c x) (j x) (m x) :=
  Geometry.chooseCost_poly pm (insideCost_poly pw pc pj)

theorem outsideCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pm : Poly m) :
    Poly fun x => outsideCost (w x) (c x) (j x) (m x) :=
  Geometry.chooseCost_poly pm ((insideCost_poly pw pc pj).plus (constant 1))

theorem crowdCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pm : Poly m) (ph : Poly h) :
    Poly fun x => crowdCost (w x) (c x) (j x) (m x) (h x) :=
  ((ballCost_poly pw pc pj pm).plus (ballCost_poly pw pc pj
    pm)).plus (((constant 16).times (ph.plus (constant 1))).times
    (pm.plus (constant 1)))

theorem pickCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pm : Poly m) (ph : Poly h) (pl : Poly l) :
    Poly fun x => pickCost (w x) (c x) (j x) (m x) (h x) (l x) :=
  (Geometry.chooseCost_poly pl (crowdCost_poly pw pc pj pm
    ph)).plus ((constant 8).times (pl.plus (constant 1)))

theorem packCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pm : Poly m) (ph : Poly h) (pl : Poly l) :
    Poly fun x => packCost (w x) (c x) (j x) (m x) (h x) (l x) :=
  (((pickCost_poly pw pc pj pm ph pl).plus (ballCost_poly pw
    pc pj pm)).plus (outsideCost_poly pw pc pj pm)).plus (constant 8)

theorem pairCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) :
    Poly fun x => pairCost (w x) (c x) (j x) :=
  cmpCost_poly pw pc (timesCost_poly pw pj)

theorem taskCost_poly (pw : Poly w) (pk : Poly k) (pc : Poly c) (pj : Poly j) (pm : Poly m) :
    Poly fun x => taskCost (w x) (k x) (c x) (j x) (m x) :=
  ((((Geometry.chooseCost_poly pk (anyCost_poly pw pc (timesCost_poly
    pw pj) pm)).plus (Geometry.chooseCost_poly pk ((find_time_poly
    (pw.plus pm)).plus (constant 1)))).plus (Geometry.chooseCost_poly
    (pk.times pk) (pairCost_poly pw pc pj))).plus (Geometry.chooseCost_poly
    pm (find_time_poly (pw.plus pm)))).plus (((constant 8).times
    (pk.plus (constant 1))).times (pk.plus (constant 1)))

theorem jobsCost_poly (pw : Poly w) (pk : Poly k) (pc : Poly c) (pj : Poly j) (pm : Poly m) :
    Poly fun x => jobsCost (w x) (k x) (c x) (j x) (m x) :=
  (visit_poly pm (taskCost_poly pw pk pc pj pm)).plus ((constant 8).times (pm.plus (constant 1)))

theorem flatCost_poly (pm : Poly m) :
    Poly fun x => flatCost (m x) :=
  (constant 1).plus (pm.times ((constant 8).times (pm.plus (constant 1))))

theorem baseCost_poly (pk : Poly k) (pm : Poly m) :
    Poly fun x => baseCost (k x) (m x) :=
  ((flatCost_poly pm).plus (Geometry.chooseCost_poly pk (Geometry.chooseCost_poly
    (pm.times pm) (find_time_poly pk)))).plus (constant 4)

theorem groups_poly (par : Parameters) (pk : Poly k) :
    Poly fun x => groupsCost par (k x) :=
  let t := Carve.layers par.D par.H
  let pw := (constant (t+1)).plus ((constant 10).plus pk)
  let pc := read_poly pk
  let pm := constant par.M
  let p := packCost_poly pw pc (timesCost_poly pw (constant 0)) pm (constant par.D) (constant t)
  (((constant 1).plus (pm.times p)).plus (jobsCost_poly pw pk pc (constant 0) pm)).plus (constant 8)

theorem arrange_poly (par : Parameters) (pk : Poly k) :
    Poly fun x => arrangeCost par (k x) :=
  let ps := (constant 1).plus ((constant par.M).times ((groups_poly par pk).plus (constant 8)))
  (ps.plus (baseCost_poly pk (constant par.M))).plus (constant 6)

theorem issue_poly (par : Parameters) (pk : Poly k) (pw : Poly w) :
    Poly fun x => issueCost par (k x) (w x) :=
  ((prepCost_poly par pk pw).plus (arrange_poly par pw)).plus (constant 12)

end Windows

end Orienteering.Binary
