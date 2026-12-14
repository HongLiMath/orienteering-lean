import Orienteering.BinaryMarkOptions

namespace Orienteering.Binary

namespace Marks
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}

theorem limit_poly (pk : Poly k) (pj : Poly j) :
    Poly fun i => limit (k i) (j i) :=
  ((pj.times pk).plus (pj.times pk)).plus (constant 1)

theorem preferCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => preferCost (k i) (b i) (n i) (m i) :=
  (cmpCost_poly (profitWidth_poly pk pb pn pm) (profitCost_poly
    pk pb pn pm) (profitCost_poly pk pb pn pm)).plus (constant 8)

theorem executeCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pj : Poly j) :
    Poly fun i => executeCost (k i) (b i) (n i) (j i) :=
  let pc := scan_poly pk pb pn (pj.times pk) pj
  ((((((chargesCost_poly pk pb).plus pc).plus pc).plus pc).plus
    pc).plus (preferCost_poly pk (weightWidth_poly pk pb) (Flow.room_poly
    pk) (limit_poly pk pj))).plus ((constant 128).times (((limit_poly
    pk pj).plus pj).plus (constant 1)))

theorem scoreCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => scoreCost (k i) (b i) (n i) (m i) :=
  ((Geometry.chooseCost_poly pn ((Geometry.chooseCost_poly
    pk (find_time_poly pk)).plus (constant 2))).plus (profitCost_poly
    pk pb pn pm)).plus ((constant 8).times (pm.plus (constant 1)))

theorem betterCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => betterCost (k i) (b i) (n i) (m i) :=
  (cmpCost_poly (profitWidth_poly pk pb pn pm) (scoreCost_poly
    pk pb pn pm) (scoreCost_poly pk pb pn pm)).plus (constant 5)

theorem bestCost_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pj : Poly j) :
    Poly fun i => bestCost (k i) (b i) (n i) (j i) :=
  let pw := weightWidth_poly pk pb
  ((((executeCost_poly pk pb pn pj).plus (Forest.produce_poly
    pk pb)).plus (Flow.increments_poly pk pw)).plus (betterCost_poly
    pk pw (Flow.room_poly pk) (limit_poly pk pj))).plus ((constant 8).times
    (pj.plus (constant 1)))

theorem memberCost_poly (pk : Poly k) :
    Poly fun i => memberCost (k i) :=
  cmpCost_poly pk (read_poly pk) (constant 0)

open Discount
theorem rings_poly (pk : Poly k) (pb : Poly b) (N : Nat) :
    Poly fun i => ringsCost (k i) (b i) i N :=
  (((Forest.produce_poly pk pb).plus (timesCost_poly ((constant 100).plus pk) (constant 0))).plus
    (Reserves.close_poly pk ((constant 100).plus pk) (weightWidth_poly pk pb)
      (memberCost_poly pk) N)).plus (constant 8)

theorem options_poly (pk : Poly k) (pb : Poly b) (pj : Poly j) (N : Nat) :
    Poly fun i => optionsCost (k i) (b i) i (j i) N :=
  ((bestCost_poly pk pb Poly.input pj).plus (rings_poly pk pb N)).plus
    (((constant 16).times (pj.plus (constant 1))).times
      ((Reserve.fixed_power N).plus (constant 1)))

end Marks

end Orienteering.Binary
