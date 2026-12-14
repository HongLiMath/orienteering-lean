import Orienteering.BinaryOfferWalk

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow Poly
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (tasks windowsAt areaTest)
variable {k b c N n i m t j H R : Nat → Nat}
variable {h w l d f z : Nat → Nat}

theorem scale_bound (d : Poly k) : Poly fun i => Movement.scale (k i) :=
  (constant 4).times (d.plus (constant 1))

theorem patch_poly (u : Poly n) (e : Poly j) :
    Poly fun i => Evaluation.patchCost (n i) (j i) :=
  (Evaluation.patched_poly u e).1

theorem tour_poly (u : Poly n) : Poly fun i => Evaluation.tourRoom (n i) :=
  (Evaluation.patched_poly u (constant 0)).2

theorem widthAt_poly (pc : Poly c) (pm : Poly m) (pj : Poly j) (pn : Poly n) :
    Poly fun i => widthAt (c i) (m i) (j i) (n i) :=
  (pm.plus pj).plus ((pc.plus (constant 1)).times pn)

theorem offerRoom_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => offerRoom (k i) (n i) :=
  ((pk.plus pn).plus ((constant 2).times (tour_poly pn))).plus
    ((constant 2).times (pn.plus ((constant 2).times (pn.plus
    (constant 1)))))

theorem cutCost_poly (pw : Poly w) (pn : Poly n) :
    Poly fun i => cutCost (w i) (n i) :=
  (pn.times (((less_poly (pw.plus (constant 1))).plus (add_poly
    (pw.plus (constant 1)))).plus (constant 12))).plus (constant 1)

theorem timeCost_poly (pc : Poly c) (pm : Poly m) (pj : Poly j) (pn : Poly n) :
    Poly fun i => timeCost (c i) (m i) (j i) (n i) :=
  ((scale_cost_poly (pm.plus pj)).plus (cutCost_poly (widthAt_poly
    pc pm pj pn) pn)).plus (constant 6)

theorem completeCost_poly (pk : Poly k) (pn : Poly n) (ph : Poly h) :
    Poly fun i => completeCost (k i) (n i) (h i) :=
  ((Rounding.scanCost_poly pk ph).plus (Rounding.scanCost_poly
    pk pn)).plus ((constant 6).times (pn.plus (constant 1)))

theorem snapshotCost_poly (pk : Poly k) (pc : Poly c) (pm : Poly m) (pj : Poly j) (pn : Poly n) (ph : Poly h) :
    Poly fun i => snapshotCost (k i) (c i) (m i) (j i) (n i) (h i) :=
  ((timeCost_poly pc pm pj pn).plus (completeCost_poly pk (pn.plus
    pn) ph)).plus ((constant 6).times (pn.plus (constant 1)))

theorem copyCost_poly (pn : Poly n) :
    Poly fun i => copyCost (n i) :=
  ((constant 32).times (pn.plus (constant 1))).times (pn.plus (constant 1))

theorem unpackCost_poly (pb : Poly b) :
    Poly fun i => unpackCost (b i) :=
  (((((constant 2).times (pb.plus (constant 1))).plus (constant 1)).times
    (gcd_step_poly (pb.plus (constant 1)))).plus (constant 1)).plus
    (copyCost_poly (pb.plus (constant 1)))

theorem journalCost_poly (pw : Poly w) (pn : Poly n) :
    Poly fun i => journalCost (w i) (n i) :=
  (visit_poly pn ((unpackCost_poly pw).plus (constant 12))).plus (constant 8)

theorem accessCost_poly (pk : Poly k) :
    Poly fun i => accessCost (k i) :=
  ((read_poly pk).plus (unpackCost_poly pk)).plus (constant 4)

theorem tallyCost_poly (pn : Poly n) :
    Poly fun i => tallyCost (n i) :=
  (pn.times (collect_poly pn)).plus (constant 1)

theorem travelCost_poly (pn : Poly n) :
    Poly fun i => travelCost (n i) :=
  ((pn.plus (constant 1)).times (travel_poly pn)).plus (read_poly pn)

theorem prunedCost_poly (pk : Poly k) (pn : Poly n) (pj : Poly j) :
    Poly fun i => prunedCost (k i) (n i) (j i) :=
  (((scale_bound pk).times (Evaluation.tree_pass_poly pn pj)).plus
    (tallyCost_poly (pk.plus pn))).plus (constant 4)

theorem improvesCost_poly (pk : Poly k) (pn : Poly n) (pj : Poly j) :
    Poly fun i => improvesCost (k i) (n i) (j i) :=
  (((prunedCost_poly pk pn pj).plus (prunedCost_poly pk pn
    pj)).plus (less_poly ((width_poly (pk.plus pn)).plus (constant 1)))).plus
    (constant 6)

theorem creditCost_poly (pn : Poly n) :
    Poly fun i => creditCost (n i) :=
  (tallyCost_poly pn).plus ((constant 4).times (pn.plus (constant 2)))

theorem winsCost_poly (pw : Poly w) :
    Poly fun i => winsCost (w i) :=
  ((constant 3).times ((less_poly (pw.plus (constant 1))).plus (constant 2))).plus (constant 10)

theorem pickCost_poly (pn : Poly n) :
    Poly fun i => pickCost (n i) :=
  (((((creditCost_poly pn).plus (creditCost_poly pn)).plus
    (travelCost_poly pn)).plus (travelCost_poly pn)).plus (winsCost_poly
    (width_poly pn))).plus (constant 12)

theorem payCost_poly (pw : Poly w) :
    Poly fun i => payCost (w i) :=
  (((less_poly (pw.plus (constant 1))).plus (constant 2)).plus
    (unpackCost_poly pw)).plus (constant 6)

theorem adjustedCost_poly (pn : Poly n) :
    Poly fun i => adjustedCost (n i) :=
  let pw := ((width_poly pn).plus pn).plus (constant 1)
  (((((read_poly pn).plus (read_poly pn)).plus (add_poly (pw.plus
    (constant 1)))).plus ((add_poly (((pw.plus pn).plus (constant 1)).plus
    (constant 1))).plus (constant 2))).plus (unpackCost_poly ((pw.plus
    pn).plus (constant 1)))).plus (constant 12)

theorem recordCost_poly (pn : Poly n) :
    Poly fun i => recordCost (n i) :=
  ((((creditCost_poly pn).plus (travelCost_poly pn)).plus (payCost_poly
    (width_poly pn))).plus (adjustedCost_poly pn)).plus (constant 12)

theorem offerCost_poly (pn : Poly n) :
    Poly fun i => offerCost (n i) :=
  ((((tallyCost_poly pn).plus (pickCost_poly pn)).plus (recordCost_poly
    pn)).plus ((constant 4).times (pn.plus (constant 1)))).plus
    (constant 8)

theorem tollCost_poly (pk : Poly k) (pj : Poly j) :
    Poly fun i => tollCost (k i) (j i) :=
  ((((read_poly pk).plus (read_poly pk)).plus (add_poly ((pk.plus
    (constant 1)).plus (constant 1)))).plus pj).plus (constant 8)

theorem expandCost_poly (pk : Poly k) (pn : Poly n) (pj : Poly j) :
    Poly fun i => expandCost (k i) (n i) (j i) :=
  many_poly pn (Flow.solve_poly pk (pk.plus (constant 1)) (tollCost_poly
    pk pj) pn) (pn.plus (constant 1))

theorem patchedCost_poly (pk : Poly k) (pn : Poly n) (pj : Poly j) :
    Poly fun i => patchedCost (k i) (n i) (j i) :=
  (expandCost_poly pk pn pj).plus ((scale_bound pk).times (patch_poly pn pj))

theorem offerWalkCost_poly (pk : Poly k) (pn : Poly n) (pj : Poly j) :
    Poly fun i => offerWalkCost (k i) (n i) (j i) :=
  (((patchedCost_poly pk pn pj).plus ((scale_bound pk).times
    (Evaluation.chord_work_poly pn))).plus (offerCost_poly (offerRoom_poly
    pk pn))).plus (constant 8)
end Mixing

end Orienteering.Binary
