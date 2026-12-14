import Orienteering.BinaryMarkedPoly

namespace Orienteering.Binary

namespace Marked
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}
open Discount

theorem pair_poly (pn : Poly n) (pk : Poly k) (pb : Poly b)
    (ph : Poly h) (pm : Poly m) (N t r j : Nat) :
    Poly fun i => pairCost (n i) (k i) (b i) (h (n i)) j (m (n i)) r N t :=
  let h₀ := composed ph pn
  let e := entries_poly pn pk pb N
  let a := Forest.produce_poly pk pb
  let v := (constant (r+500)).plus pk
  let w := timesCost_poly v (constant 0)
  let z := composed (Evaluation.task_pair_poly ph pm N t j) pn
  let y := ((z.plus ((constant 3).times pn)).plus ((constant 4).times h₀)).plus (constant 1)
  let p := apply_poly pk (Marks.weightWidth_poly pk pb) v h₀ y (constant j) (composed pm pn)
  (((((((a.plus a).plus (constant 6)).plus e).plus e).plus w).plus w).plus p).plus
    ((constant 20).times (pk.plus (constant 1)))

theorem rows_poly (pn : Poly n) (pk : Poly k) (ph : Poly h) (pm : Poly m) (N t r j : Nat) :
    Poly fun i => rowsCost (n i) (k i) (h (n i)) j (m (n i)) r N t :=
  let z := composed (Evaluation.task_pair_poly ph pm N t j) pn
  many_poly (composed Param.grid_poly pk)
    (pair_poly pn pk (Forest.grid_width_poly pk) ph pm N t r j)
    z

theorem count_poly (pn : Poly n) (pk : Poly k) (ph : Poly h) (pm : Poly m) (N t j : Nat) :
    Poly fun i => rowCount (n i) (k i) (h (n i)) j (m (n i)) N t :=
  let z := composed (Evaluation.task_pair_poly ph pm N t j) pn
  Evaluation.repeated_poly (composed Param.grid_poly pk)
    z

end Marked

end Orienteering.Binary
