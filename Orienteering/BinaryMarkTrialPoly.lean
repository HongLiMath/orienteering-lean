import Orienteering.BinaryMarkTrial

namespace Orienteering.Binary

namespace Marks
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}

theorem band_poly (pk : Poly k) :
    Poly fun i => bandCost (k i) :=
  let a := (constant 250).plus pk
  cmpCost_poly a (read_poly pk) (timesCost_poly a (constant 0))

theorem region_poly (pk : Poly k) (pm : Poly m) :
    Poly fun i => regionCost (k i) (m i) :=
  let c := band_poly pk
  let y := pk.plus (constant 1)
  let a := ((find_time_poly pk).plus (Geometry.chooseCost_poly pm (constant 6))).plus (constant 4)
  (((Geometry.chooseCost_poly pk c).plus (Geometry.chooseCost_poly pk a)).plus
    (Geometry.chooseCost_poly (pk.times pk) c)).plus (((constant 8).times y).times y)

theorem trial_poly (pk : Poly k) (pb : Poly b) (pn : Poly n) (pm : Poly m) :
    Poly fun i => trialCost (k i) (b i) (n i) (m i) :=
  let z := pn.plus (constant 1)
  let a := Flow.zone_poly pk pb pk pn (constant 1) z (composed Evaluation.landmark_rate_poly pn)
  ((region_poly pk pm).plus a).plus (((constant 32).times z).times z)

end Marks

end Orienteering.Binary
