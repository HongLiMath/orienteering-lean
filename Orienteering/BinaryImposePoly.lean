import Orienteering.BinaryImposeMetric

namespace Orienteering.Binary

namespace Geometry
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b c j t w n h i m l s p : Nat → Nat}

theorem sumCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) :
    Poly fun i => sumCost (w i) (c i) (j i) :=
  ((pc.plus pj).plus (add_poly (pw.plus (constant 1)))).plus (constant 8)

theorem timesCost_poly (pw : Poly w) (pc : Poly c) :
    Poly fun i => timesCost (w i) (c i) :=
  (pc.plus (scale_cost_poly pw)).plus (constant 4)

theorem divideByCost_poly (pw : Poly w) (pc : Poly c) :
    Poly fun i => divideByCost (w i) (c i) :=
  ((pc.plus (Flow.counter_poly pw)).plus ((((linear_poly (pw.plus
    (constant 1))).plus (constant 6)).plus (mul_poly (pw.plus
    (constant 1)))).plus (constant 2))).plus (constant 6)

theorem cmpCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) :
    Poly fun i => cmpCost (w i) (c i) (j i) :=
  ((pc.plus pj).plus ((less_poly (pw.plus (constant 1))).plus (constant 2))).plus (constant 4)

theorem bandWidth_poly (pk : Poly k) :
    Poly fun i => bandWidth (k i) :=
  (pk.plus ((constant 5).plus pk)).plus (constant 1)

theorem bandCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) :
    Poly fun i => bandCost (w i) (c i) (j i) :=
  cmpCost_poly pw pc (sumCost_poly pw pc (timesCost_poly pw pj))

theorem nearCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) :
    Poly fun i => nearCost (w i) (c i) (j i) :=
  ((constant 2).times (bandCost_poly pw pc pj)).plus (constant 4)

theorem allowedCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) :
    Poly fun i => allowedCost (w i) (c i) (j i) :=
  ((constant 4).times (bandCost_poly pw pc pj)).plus (constant 8)

theorem betterCost_poly (pw : Poly w) (pc : Poly c) :
    Poly fun i => betterCost (w i) (c i) :=
  cmpCost_poly pw (sumCost_poly pw pc pc) (sumCost_poly pw pc pc)

theorem bestCost_poly (pw : Poly w) (pc : Poly c) (pn : Poly n) :
    Poly fun i => bestCost (w i) (c i) (n i) :=
  (pn.times ((betterCost_poly pw pc).plus (constant 6))).plus (constant 1)

theorem chooseCost_poly (pn : Poly n) (pc : Poly c) :
    Poly fun i => chooseCost (n i) (c i) :=
  (pn.times (pc.plus (constant 6))).plus (constant 1)

theorem gateCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pt : Poly t) (pn : Poly n) :
    Poly fun i => gateCost (w i) (c i) (j i) (t i) (n i) :=
  ((chooseCost_poly pn (nearCost_poly pw pj pt)).plus (bestCost_poly pw pc pn)).plus (constant 4)

theorem redirectCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pt : Poly t) (pn : Poly n) :
    Poly fun i => redirectCost (w i) (c i) (j i) (t i) (n i) :=
  ((((allowedCost_poly pw pj pt).plus (gateCost_poly pw pc
    pj pt pn)).plus (sumCost_poly pw pc pc)).plus pc).plus (constant 8)

theorem distanceWidth_poly (pk : Poly k) (d : Nat) :
    Poly fun i => distanceWidth (k i) d := by
  induction d with
  | zero => exact pk
  | succ d ih => exact (ih.plus ih).plus (constant 1)

theorem imposeCost_poly (pw : Poly w) (pc : Poly c) (pj : Poly j) (pt : Poly t)
    (pn : Poly n) (d : Nat) :
    Poly fun i => imposeCost (w i) (c i) (j i) (t i) (n i) d := by
  induction d with
  | zero => exact pc
  | succ d ih => exact redirectCost_poly pw ih pj pt pn

end Geometry

end Orienteering.Binary
