import Orienteering.BinaryLandNet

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


theorem outer_net_poly (z : Poly f) (a : Poly g) (d : Poly j) (h : Poly u) :
    Poly fun i => outerNetCost (f i) (g i) (j i) (u i) :=
  let S := Evaluation.space_poly z
  let P := S.plus (constant 2)
  let L := (columns d).plus (constant 1)
  let M := ((z.times z).plus (P.times P)).plus (S.times (S.times L))
  (prepare_time_poly a P M (Evaluation.path_poly (h.plus (constant 2)) d)).plus
    ((constant 4).times (a.plus (constant 1)))

theorem lane_net_poly (σ : Calibration.Choice) : Bivariate (laneNetCost σ) := by
  intro N k z a
  let l := stepsize σ
  let c := config σ
  have U := composed (sub_poly l) z
  have b := U.plus (subdivision_poly l a)
  have n := composed (Evaluation.width_poly l) z
  have m := composed (inner_poly c) U
  have p := prepare_time_poly b (composed (stateBound_poly c) U)
    (composed (arcs_poly c) U) (composed (trace_poly c) U)
  have q := (all_cost_poly z U b n m a).plus (outer_net_poly z a n m)
  exact (p.plus (q.plus (constant 6))).plus (constant 8)

theorem land_net_poly (c : Landmarks.Config) : Bivariate (landNetCost c) := by
  intro N k z a
  have p := (composed c.port_poly z).plus (constant 2)
  exact (prepare_time_poly a p (composed (large_rows_poly c) z)
    (composed (large_volume_poly c) z)).plus (constant 4)

end Orienteering.Binary
