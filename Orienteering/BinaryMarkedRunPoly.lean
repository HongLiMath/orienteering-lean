import Orienteering.BinaryMarkedExecute

namespace Orienteering.Binary

namespace Marked
open Bits Poly Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u : Nat → Nat}
open Discount

theorem send_poly (cfg : Landmarks.Config) (pn : Poly n) (pk : Poly k) :
    Poly fun i => sendCost (n i) (k i) (cfg.ticks (n i)) cfg.idx cfg.n cfg.k :=
  let h := Landmark.all_poly cfg.n cfg.k
  let j := Evaluation.vetCost (2*cfg.k+3)
  let r := rows_poly pn pk h cfg.ticks_poly cfg.n cfg.k cfg.idx j
  let d := count_poly pn pk h cfg.ticks_poly cfg.n cfg.k j
  let x := composed (Completion.Payload.cap_poly ((constant 7).times h)) pn
  (r.plus (visit_poly d (((Fields.screenTestCost_poly pk).plus (constant 12)).times
    (x.plus (constant 1))))).plus (constant 10)

theorem dispatch_poly (cfg : Landmarks.Config) (pn : Poly n) (pk : Poly k) :
    Poly fun i => dispatchCost (n i) (k i) (cfg.ticks (n i)) cfg.idx cfg.n cfg.k :=
  let d := count_poly pn pk (Landmark.all_poly cfg.n cfg.k) cfg.ticks_poly cfg.n cfg.k
    (Evaluation.vetCost (2*cfg.k+3))
  let z := pk.plus (constant 1)
  ((composed Forest.pairs_poly pk).plus (many_poly pk (send_poly cfg pn pk) d)).plus
    (((constant 32).times z).times z)

theorem execute_poly (cfg : Landmarks.Config) : Bivariate (executeCost cfg) := by
  intro n k pn pk
  let g := composed (Landmarks.Config.guess_poly cfg.k) pn
  let w := pk.plus g
  let z := ((composed (Evaluation.guess_work_poly cfg.k) pn).plus
    (visit_poly g ((Fields.screenCost_poly w).plus (constant 8)))).plus (constant 5)
  exact (z.plus (dispatch_poly cfg pn w)).plus ((constant 16).times (w.plus (constant 1)))

end Marked

end Orienteering.Binary
