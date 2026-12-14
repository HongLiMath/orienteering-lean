import Orienteering.BinaryPivot

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}
variable {H t i : Nat → Nat}
variable {h r u a d e f g p q : Nat → Nat}

theorem fetchCost_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => fetchCost (k i) (n i) :=
  (pn.times ((constant 4).times (((constant 2).times ((pk.plus
    pn).plus (constant 1))).plus (constant 1)))).plus (constant 2)

theorem divergenceCost_poly (pk : Poly k) :
    Poly fun i => divergenceCost (k i) :=
  (((add_poly (constant 2)).plus (constant 2)).plus ((constant 8).times
    (pk.plus (constant 1)))).plus (constant 6)

theorem fluxCost_poly (pk : Poly k) (pn : Poly n) (ph : Poly h) :
    Poly fun i => fluxCost (k i) (n i) (h i) :=
  ((((fetchCost_poly pk pn).plus (divergenceCost_poly pk)).plus
    (mul_poly (((pn.times pn).plus (constant 1)).plus (constant 1)))).plus
    ph).plus (constant 8)

theorem netCost_poly (pk : Poly k) (pn : Poly n) (ph : Poly h) :
    Poly fun i => netCost (k i) (n i) (h i) :=
  sum_poly ((((pn.times pn).plus (constant 1)).plus (constant 1)).times
    pn) pn (fluxCost_poly pk pn ph)

theorem cycleCost_poly (pk : Poly k) (pn : Poly n) (ph : Poly h) (pm : Poly m) :
    Poly fun i => cycleCost (k i) (n i) (h i) (m i) :=
  (pm.times ((((netCost_poly pk pn ph).plus ph).plus ((constant 8).times
    (pk.plus (constant 1)))).plus (constant 12))).plus (constant 1)

theorem openCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) :
    Poly fun i => openCost (k i) (n i) (b i) :=
  (((fetchCost_poly pk pn).plus (cost_poly (pb.plus (constant 1)))).plus
    (cost_poly (pb.plus (constant 1)))).plus (constant 8)

theorem selectCost_poly (pn : Poly n) (pm : Poly m) :
    Poly fun i => selectCost (n i) (m i) :=
  (pn.times (pm.plus (constant 6))).plus (constant 1)

theorem maskCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) :
    Poly fun i => maskCost (k i) (n i) (b i) :=
  ((openCost_poly pk pn pb).plus (fetchCost_poly pk pn)).plus (constant 4)

theorem directionCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (ph : Poly h) :
    Poly fun i => directionCost (k i) (n i) (b i) (h i) :=
  (((selectCost_poly pn (openCost_poly pk pn pb)).plus (cycleCost_poly
    pk pn ph pn)).plus (visit_poly pn ((maskCost_poly pk pn pb).plus
    (constant 2)))).plus (constant 8)

theorem discountCost_poly (pk : Poly k) (pb : Poly b) :
    Poly fun i => discountCost (k i) (b i) :=
  ((Flow.cross_poly pk).plus (mul_poly (pb.plus (constant 1)))).plus (constant 4)

theorem residualBits_poly (pm : Poly m) (pb : Poly b) :
    Poly fun i => residualBits (m i) (b i) :=
  (pb.plus ((pb.plus (constant 1)).times pm)).plus (constant 1)

theorem residualCost_poly (pk : Poly k) (pb : Poly b) (pm : Poly m) :
    Poly fun i => residualCost (k i) (b i) (m i) :=
  (((read_poly pk).plus (sum_poly ((pb.plus (constant 1)).times
    pm) pm (discountCost_poly pk pb))).plus ((add_poly ((residualBits_poly
    pm pb).plus (constant 1))).plus (constant 2))).plus (constant 6)

theorem productCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (pc : Poly c) (pj : Poly j) :
    Poly fun i => productCost (k i) (n i) (b i) (c i) (j i) :=
  (((fetchCost_poly pk pn).plus pj).plus (mul_poly ((pb.plus
    pc).plus (constant 1)))).plus (constant 6)

theorem massCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) :
    Poly fun i => massCost (k i) (n i) (b i) :=
  sum_poly ((pb.plus (constant 1)).times pn) pn (productCost_poly
    pk pn pb (constant 0) (Flow.cross_poly pk))

theorem rateTermCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (pc : Poly c) :
    Poly fun i => rateTermCost (k i) (n i) (b i) (c i) :=
  ((((massCost_poly pk pn pc).plus (massCost_poly pk pn (pn.times
    pn))).plus ((less_poly ((((pc.plus (constant 1)).times pn).plus
    (constant 1)).plus (constant 1))).plus (constant 2))).plus
    (mul_poly ((pb.plus (((pn.times pn).plus (constant 1)).times
    pn)).plus (constant 1)))).plus (constant 10)

theorem rateWidth_poly (pn : Poly n) (pb : Poly b) (pw : Poly w) :
    Poly fun i => rateWidth (n i) (b i) (w i) :=
  (((((pn.times pn).plus pw).plus (constant 1)).times pn).plus
    (((pb.plus (((pn.times pn).plus (constant 1)).times pn)).plus
    (constant 1)).times pn)).plus (constant 1)

theorem rateCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (pc : Poly c) (pw : Poly w) (pj : Poly j) :
    Poly fun i => rateCost (k i) (n i) (b i) (c i) (w i) (j i) :=
  (((sum_poly ((((pn.times pn).plus pw).plus (constant 1)).times
    pn) pn (productCost_poly pk pn (pn.times pn) pw pj)).plus
    (sum_poly (((pb.plus (((pn.times pn).plus (constant 1)).times
    pn)).plus (constant 1)).times pn) pn (rateTermCost_poly pk
    pn pb pc))).plus (add_poly ((rateWidth_poly pn pb pw).plus
    (constant 1)))).plus (constant 8)

theorem signCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (pc : Poly c) (pw : Poly w) (pj : Poly j) :
    Poly fun i => signCost (k i) (n i) (b i) (c i) (w i) (j i) :=
  (((rateCost_poly pk pn pb pc pw pj).plus ((less_poly ((rateWidth_poly
    pn pb pw).plus (constant 1))).plus (constant 2))).plus (visit_poly
    pn (((fetchCost_poly pk pn).plus (constant 4)).plus (constant 2)))).plus
    (constant 8)

theorem width_poly (pn : Poly n) (pc : Poly c) :
    Poly fun i => width (n i) (c i) :=
  (((pc.plus (constant 2)).plus (pn.times pn)).plus (((pc.plus
    (constant 1)).times pn).plus (constant 2))).plus (((pn.times
    pn).plus (constant 1)).times pn)

theorem edgeLimitCost_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) :
    Poly fun i => edgeLimitCost (k i) (n i) (c i) :=
  (((fetchCost_poly pk pn).plus (fetchCost_poly pk pn)).plus
    ((add_poly ((pc.plus (constant 1)).plus (constant 1))).plus
    (constant 2))).plus (constant 10)

theorem blockLimitCost_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) :
    Poly fun i => blockLimitCost (k i) (n i) (c i) :=
  let pu := (add_poly ((((pc.plus (constant 1)).times pn).plus (constant 2)).plus (constant 1))).plus (constant 2)
  (((((massCost_poly pk pn pc).plus (massCost_poly pk pn (pn.times
    pn))).plus ((less_poly ((((pc.plus (constant 1)).times pn).plus
    (constant 1)).plus (constant 1))).plus (constant 2))).plus
    pu).plus pu).plus (constant 14)

theorem limitsCost_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) :
    Poly fun i => limitsCost (k i) (n i) (c i) :=
  let pu := visit_poly pn (edgeLimitCost_poly pk pn pc)
  ((pu.plus pu).plus (visit_poly pn (blockLimitCost_poly pk
    pn pc))).plus ((constant 12).times (pn.plus (constant 1)))

theorem capAtCost_poly (ph : Poly h) :
    Poly fun i => capAtCost (h i) :=
  ((((cost_poly ((ph.plus ph).plus (constant 1))).plus (less_poly
    (ph.plus (constant 1)))).plus (mul_poly (((ph.plus ph).plus
    ph).plus (constant 1)))).plus (less_poly (((ph.plus ph).plus
    ph).plus (constant 1)))).plus (constant 14)

theorem capCost_poly (ph : Poly h) (pn : Poly n) :
    Poly fun i => capCost (h i) (n i) :=
  (pn.times ((capAtCost_poly ph).plus (constant 4))).plus (constant 1)

theorem pushCost_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) (ph : Poly h) :
    Poly fun i => pushCost (k i) (n i) (c i) (h i) :=
  ((((fetchCost_poly pk pn).plus (fetchCost_poly pk pn)).plus
    (mul_poly ((ph.plus (pn.times pn)).plus (constant 1)))).plus
    (add_poly (((pc.plus (ph.plus (pn.times pn))).plus (constant 1)).plus
    (constant 1)))).plus (constant 10)

theorem pivotCost_poly (pk : Poly k) (pn : Poly n) (pb : Poly b) (pc : Poly c) (pw : Poly w) (pj : Poly j) :
    Poly fun i => pivotCost (k i) (n i) (b i) (c i) (w i) (j i) :=
  let ph := width_poly pn pc
  ((((signCost_poly pk pn pb pc pw pj).plus (limitsCost_poly
    pk pn pc)).plus ((capCost_poly ph ((constant 3).times pn)).plus
    (constant 4))).plus (visit_poly pn ((pushCost_poly pk pn pc
    (ph.plus ph)).plus (constant 2)))).plus (constant 12)

theorem pivotWidth_poly (pn : Poly n) (pc : Poly c) :
    Poly fun i => pivotWidth (n i) (c i) :=
  (pc.plus (((width_poly pn pc).plus (width_poly pn pc)).plus (pn.times pn))).plus (constant 1)
end Rounding

end Flow

end Orienteering.Binary
