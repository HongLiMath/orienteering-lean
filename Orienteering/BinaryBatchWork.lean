import Orienteering.BinaryBatchPair

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops
variable {j : Nat → Nat}

variable {u v : Nat → Nat}

variable {t r s : Nat → Nat}
open Refine Calibration

open Growth.Completion.Restricted.Series


theorem rename_poly (a : Poly f) (b : Poly g) :
    Poly fun i => renameCost (f i) (g i) :=
  (constant 32).times ((((a.plus b).plus a).plus a).plus (constant 1))

theorem merge_poly (a : Poly f) (b : Poly g) (h : Poly j) (c : Poly t) :
    Poly fun i => mergeCost (f i) (g i) (j i) (t i) :=
  let d := Evaluation.joint_poly a b
  let u := (h.plus c).plus (visit_poly a (rename_poly a d))
  let v := (u.plus (visit_poly b (rename_poly b d))).plus
    ((constant 8).times (a.plus (constant 1)))
  v.plus ((constant 24).times ((a.plus b).plus (constant 1)))

theorem four_cost_poly (σ : Calibration.Choice) : Bivariate (fourCost σ) := by
  intro N k p q
  have l := lane_net_poly σ p q
  have g := land_net_poly (Landmarks.settingFor breadth (level σ) 0) p q
  have n := composed (lane_poly σ) p
  have m := composed (large_poly breadth (level σ)) p
  have a := Evaluation.joint_poly n n
  exact merge_poly m (Evaluation.joint_poly n a) g (merge_poly n a l (merge_poly n n l l))

theorem radius_net_poly (σ : Calibration.Choice) : Bivariate (radiusNetCost σ) := by
  intro N k p q
  have a := (read_poly q).plus (less_poly (q.plus (constant 1)))
  exact (a.plus ((four_cost_poly σ p q).plus (constant 1))).plus (constant 8)

theorem solve_batch_poly : Bivariate solveBatchCost := by
  intro N k p q
  have x := visit_poly (p.times p) (radius_net_poly Calibration.choice p q)
  exact (x.plus (arm_work_poly p q)).plus (constant 4)

theorem pivot_batch_poly : Bivariate pivotBatchCost := by
  intro n k p q
  have a := solve_batch_poly p q
  have l := (graph_count_poly p).times ((outer_room_poly Calibration.choice p).plus (constant 1))
  have z := (l.plus l).plus (constant 1)
  exact ((a.plus a).plus (((constant 8).times (p.plus (constant 2))).times z)).plus
    ((constant 4).times z)

end Orienteering.Binary
