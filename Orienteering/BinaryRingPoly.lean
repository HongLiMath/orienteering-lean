import Orienteering.BinaryBundleCandidates

namespace Orienteering.Binary

namespace Reserves
open Bits Growth Poly
open Discount.Reserve Discount.Recovery
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b c N n i m t j H R h w l : Nat → Nat}

theorem frame_bound (pk : Poly k) : Poly fun i => Evaluation.frameRoom (k i) :=
  composed Evaluation.frame_poly_bound pk

theorem reachesCost_poly (pk : Poly k) (pw : Poly w) :
    Poly fun i => reachesCost (k i) (w i) :=
  ((read_poly pk).plus ((less_poly (pw.plus (constant 1))).plus (constant 2))).plus (constant 6)

theorem farCost_poly (pk : Poly k) (pw : Poly w) (pj : Poly j) :
    Poly fun i => farCost (k i) (w i) (j i) :=
  (pk.plus (constant 1)).times ((pj.plus (reachesCost_poly pk pw)).plus (constant 8))

theorem stopCost_poly (pk : Poly k) (pw : Poly w) (pn : Poly n) :
    Poly fun i => stopCost (k i) (w i) (n i) :=
  (pn.times (((reachesCost_poly pk pw).plus ((add_poly (pw.plus
    (constant 1))).plus (constant 2))).plus (constant 12))).plus
    (constant 1)

theorem firstWidth_poly (pk : Poly k) (pb : Poly b) :
    Poly fun i => firstWidth (k i) (b i) :=
  (pb.plus ((pk.plus (constant 1)).times pk)).plus pk

theorem firstCost_poly (pk : Poly k) (pw : Poly w) (pj : Poly j) :
    Poly fun i => firstCost (k i) (w i) (j i) :=
  (((((pk.plus (constant 1)).times (pj.plus (constant 8))).plus
    (farCost_poly pk pw pj)).plus (Rounding.bridge_poly ((constant 3).times
    pk))).plus (stopCost_poly pk pw pk)).plus (constant 8)

theorem readChargeCost_poly (pc : Poly c) :
    Poly fun i => readChargeCost (c i) :=
  (Mixing.unpackCost_poly pc).plus ((constant 4).times (pc.plus (constant 1)))

theorem fromCost_poly (pk : Poly k) (pc : Poly c) :
    Poly fun i => fromCost (k i) (c i) :=
  ((Flow.increments_poly pk pc).plus (visit_poly (frame_bound
    pk) (readChargeCost_poly pc))).plus (constant 6)

theorem segmentsCost_poly (pk : Poly k) (pb : Poly b) (pj : Poly j) :
    Poly fun i => segmentsCost (k i) (b i) (j i) :=
  (visit_poly (frame_bound pk) (firstCost_poly pk (firstWidth_poly
    pk pb) pj)).plus ((constant 8).times ((frame_bound pk).plus
    (constant 1)))

theorem slicesCost_poly (pk : Poly k) (pb : Poly b) (pc : Poly c) (pj : Poly j) :
    Poly fun i => slicesCost (k i) (b i) (c i) (j i) :=
  (((Mixing.journalCost_poly pc ((constant 3).times pk)).plus
    (fromCost_poly pk pc)).plus (segmentsCost_poly pk pb pj)).plus
    ((constant 8).times (((constant 3).times pk).plus (constant 1)))

theorem close_poly (pk : Poly k) (pb : Poly b) (pc : Poly c) (pj : Poly j) (K : Nat) :
    Poly fun i => closeCost i (k i) (b i) (c i) (j i) K :=
  (Mixing.overhead_poly pk pc pj).times
    (((slicesCost_poly pk pb pc pj).plus (Evaluation.close_poly pj K)).plus (constant 4))

theorem bank_poly (pk : Poly k) (pb : Poly b) (pc : Poly c) (pj : Poly j) (D : Nat) :
    Poly fun i => bankCost i (k i) (b i) (c i) (j i) D :=
  let a := close_poly pk pb pc pj D
  (a.plus a).plus ((constant 4).times ((fixed_power D).plus (constant 1)))

theorem candidates_poly (pk : Poly k) (ph : Poly h) (pt : Poly t) (pj : Poly j)
    (pm : Poly m) (pb : Poly b) (pl : Poly l) (K D : Nat) :
    Poly fun i => candidatesCost i (k i) (h i) (t i) (j i) (m i) K D (b i) (l i) :=
  let pc := Forest.capacity_poly pk (constant 0) pl ((constant 3).times pk)
  let a := (close_poly pk pk pc pj K).plus (constant 2)
  let r := Mixing.interpolate_poly pk ph pt pj pm pb pl K D
  (((a.plus a).plus (bank_poly pk pk pc pj D)).plus r).plus (constant 12)

end Reserves

end Orienteering.Binary
