import Orienteering.BinaryIntegral

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}
variable {H t i : Nat → Nat}
variable {h r u a d e f g p q : Nat → Nat}

theorem stepBits_poly (pn : Poly n) :
    Poly fun i => stepBits (n i) :=
  ((pn.times pn).plus pn).plus (constant 3)

theorem shrinkCost_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => shrinkCost (k i) (n i) :=
  ((((pn.plus pn).plus pn).plus (constant 1)).times (pk.plus
    (constant 1))).times ((((constant 12).times (pk.plus (constant 1))).times
    (pk.plus (constant 1))).plus (constant 16))

theorem wireCost_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => wireCost (k i) (n i) :=
  ((((pn.plus pk).plus (constant 1)).times ((((constant 16).times
    (pk.plus (constant 1))).times (pk.plus (constant 1))).plus
    (constant 16))).plus (pn.times (((constant 8).times (pk.plus
    (constant 1))).plus (constant 12)))).plus (constant 8)

theorem hitCost_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) :
    Poly fun i => hitCost (k i) (n i) (c i) :=
  ((massCost_poly pk pn pc).plus (cost_poly ((((pc.plus (constant 1)).times
    pn).plus (constant 1)).plus (constant 1)))).plus (constant 4)

theorem findCost_poly (pn : Poly n) (pm : Poly m) :
    Poly fun i => findCost (n i) (m i) :=
  (pn.times (pm.plus (constant 6))).plus (constant 1)

theorem circulateCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (pc : Poly c) (pw : Poly w) (pj : Poly j) :
    Poly fun i => circulateCost (k i) (n i) (b i) (c i) (w i) (j i) :=
  ((directionCost_poly pk pn pc (wireCost_poly pk pn)).plus
    ((pivotCost_poly pk pn pb pc pw pj).plus (constant 4))).plus
    (constant 8)

theorem nextCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (pc : Poly c) (pw : Poly w) (pj : Poly j) :
    Poly fun i => nextCost (k i) (n i) (b i) (c i) (w i) (j i) :=
  (((findCost_poly pn (hitCost_poly pk pn pc)).plus (shrinkCost_poly
    pk pn)).plus (circulateCost_poly pk pn pb pc pw pj)).plus
    (constant 6)

theorem runCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (pc : Poly c) (pw : Poly w) (pj : Poly j) (pt : Poly t) :
    Poly fun i => runCost (k i) (n i) (b i) (c i) (w i) (j i) (t i) :=
  (pt.times ((nextCost_poly pk pn pb pc pw pj).plus (constant 6))).plus (constant 1)

theorem fullCost_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) :
    Poly fun i => fullCost (k i) (n i) (c i) :=
  ((fetchCost_poly pk pn).plus (cost_poly (pc.plus (constant 1)))).plus (constant 4)

theorem selectedCost_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) :
    Poly fun i => selectedCost (k i) (n i) (c i) :=
  (selectCost_poly pn (fullCost_poly pk pn pc)).plus ((constant 4).times (pn.plus (constant 1)))

theorem scanCost_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => scanCost (k i) (n i) :=
  (pn.times (((pk.plus (constant 1)).times ((((constant 16).times
    (pk.plus (constant 1))).times (pk.plus (constant 1))).plus
    (constant 16))).plus (constant 8))).plus (constant 4)

theorem towardCost_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => towardCost (k i) (n i) :=
  ((pn.plus pn).times ((((scanCost_poly pk pn).plus (((constant 12).times
    (pn.plus (constant 1))).times (pk.plus (constant 1)))).plus
    (((constant 8).times (pk.plus (constant 1))).times (pk.plus
    (constant 1)))).plus (constant 16))).plus ((constant 8).times
    (pn.plus (constant 1)))

theorem followCost_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => followCost (k i) (n i) :=
  (pk.times (((towardCost_poly pk pn).plus ((constant 4).times
    (pk.plus (constant 1)))).plus (constant 8))).plus (constant 1)

theorem inspectCost_poly (pk : Poly k) (pm : Poly m) :
    Poly fun i => inspectCost (k i) (m i) :=
  (pm.times ((((constant 8).times (pk.plus (constant 1))).times
    (pk.plus (constant 1))).plus (constant 24))).plus (constant 20)

theorem reopenCost_poly (pk : Poly k) (pn : Poly n) (pm : Poly m) (pt : Poly t) :
    Poly fun i => reopenCost (k i) (n i) (m i) (t i) :=
  (pt.times ((inspectCost_poly pk pm).plus (followCost_poly pk pn))).plus (constant 1)

theorem resultCost_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) :
    Poly fun i => resultCost (k i) (n i) (c i) :=
  ((selectedCost_poly pk pn pc).plus (reopenCost_poly pk pn
    (pn.plus (pn.times pk)) pn)).plus (constant 6)

theorem finalWidth_poly (pn : Poly n) (pc : Poly c) :
    Poly fun i => finalWidth (n i) (c i) :=
  pc.plus (pn.times (stepBits_poly pn))

theorem integralCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (pc : Poly c) (pw : Poly w) (pj : Poly j) :
    Poly fun i => integralCost (k i) (n i) (b i) (c i) (w i) (j i) :=
  let pd := finalWidth_poly pn pc
  ((runCost_poly pk pn pb pd pw pj pn).plus (resultCost_poly
    pk pn pd)).plus ((constant 12).times (pn.plus (constant 1)))
end Rounding

end Flow

end Orienteering.Binary
