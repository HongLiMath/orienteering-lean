import Orienteering.BinaryInterpolate

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow Poly
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation (tasks windowsAt areaTest)
variable {k b c N n i m t j H R : Nat → Nat}
variable {h w l d f z : Nat → Nat}

theorem localCost_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => localCost (k i) (n i) :=
  (((scale_bound pk).times pn).plus (tallyCost_poly (pk.plus pn))).plus (constant 4)

theorem comparisonCost_poly (pk : Poly k) (pn : Poly n) :
    Poly fun i => comparisonCost (k i) (n i) :=
  (((localCost_poly pk pn).plus (localCost_poly pk pn)).plus
    (less_poly ((width_poly (pk.plus pn)).plus (constant 1)))).plus
    (constant 6)

theorem overhead_poly (pk : Poly k) (pc : Poly c) (pj : Poly j) :
    Poly fun i => overhead (k i) (c i) (j i) :=
  (((((scale_bound pk).plus (accessCost_poly pk)).plus (Forest.scan_poly
    pk pc)).plus (unpackCost_poly pc)).plus pj).plus (constant 8)

theorem factor_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) (pm : Poly m) (pb : Poly b) (pj : Poly j) :
    Poly fun i => factor (k i) (n i) (c i) (m i) (b i) (j i) :=
  ((offerWalkCost_poly pk pn pj).plus (comparisonCost_poly
    pk pn)).plus (snapshotCost_poly pk pc pm pb pn pn)

theorem menusCost_poly (pk : Poly k) (pn : Poly n) (pc : Poly c) (pm : Poly m) (pb : Poly b) (pj : Poly j) :
    Poly fun i => menusCost (k i) (n i) (c i) (m i) (b i) (j i) :=
  (((journalCost_poly pc pn).plus (journalCost_poly pc pn)).plus
    ((overhead_poly pk pc pj).times (((factor_poly pk pn pc pm
    pb pj).plus (constant 1)).times pn))).plus (constant 8)

theorem room_poly (ph : Poly h) (pt : Poly t) (pj : Poly j) (pm : Poly m) (K D : Nat) :
    Poly fun i => menuRoom i (h i) (t i) (j i) (m i) K D :=
  (((Evaluation.use_poly ph pt pj pm K D).plus ((constant 3).times Poly.input)).plus ph).plus pt

theorem interpolate_poly (pk : Poly k) (ph : Poly h) (pt : Poly t) (pj : Poly j)
    (pm : Poly m) (pb : Poly b) (pl : Poly l) (K D : Nat) :
    Poly fun i => interpolateCost i (k i) (h i) (t i) (j i) (m i) K D (b i) (l i) :=
  menusCost_poly pk (room_poly ph pt pj pm K D)
    (Forest.capacity_poly pk (constant 0) pl ((constant 3).times pk)) pm pb pj

end Mixing

end Orienteering.Binary
