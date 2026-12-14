import Orienteering.BinaryPivots

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops
variable {j : Nat → Nat}


theorem load_poly (w : Poly f) (h : Poly g) :
    Poly fun i => loadCost (f i) (g i) :=
  let u := (constant 16).times (w.plus (constant 1))
  ((h.times u).plus (constant 1)).plus u

theorem extract_poly (w : Poly f) (h : Poly g) :
    Poly fun i => extractRate (f i) (g i) :=
  let q := h.times h
  let p := w.plus (constant 1)
  let r := ((q.times ((constant 2).times p)).plus (constant 1)).plus ((constant 6).times p)
  (q.times r).plus (constant 5)

theorem listed_poly (w : Poly f) (h : Poly g) :
    Poly fun i => listedCost (f i) (g i) :=
  let u := ((h.plus (constant 1)).times (extract_poly w h)).plus (constant 1)
  (((load_poly w h).plus (run_poly w h)).plus u).plus (constant 6)

theorem batch_poly (w : Poly f) (h : Poly g) (l : Poly j) :
    Poly fun i => batchCost (f i) (g i) (j i) :=
  (l.times ((listed_poly w h).plus ((constant 4).times (h.plus (constant 2))))).plus
    (constant 1)

theorem graph_count_poly (h : Poly f) :
    Poly fun i => Program.graphCount (f i) :=
  let q := h.times h
  q.plus (q.times q)

theorem columns (h : Poly f) : Poly fun i => Program.columns (f i) :=
  ((constant 256).times h).times h

theorem pass_bound_poly (h : Poly f) (d : Poly g) :
    Poly fun i => Program.passBound (f i) (g i) :=
  let l := h.plus (constant 1)
  (h.times (l.times l)).plus (((constant 2).times h).times d)

theorem outer_room_poly (σ : Calibration.Choice) (h : Poly f) :
    Poly fun i => outerRoom σ (f i) :=
  let n := h.plus (constant 1)
  let k := composed (network_poly σ) h
  (((n.plus k).plus (columns n)).plus (pass_bound_poly n k)).plus (k.plus (constant 1))

theorem outer_width_poly (σ : Calibration.Choice) : Bivariate (outerWidth σ) := by
  intro n b u v
  have d := ((v.plus (constant 1)).times u).plus (radius_poly v)
  exact ((generated_bits_poly σ u v).plus d).plus (emit_poly u v (composed (network_poly σ) u))

theorem arm_cost_poly : Bivariate armCost := fun u v =>
  batch_poly (outer_width_poly Calibration.choice u v) (outer_room_poly Calibration.choice u)
    (graph_count_poly u)

theorem pivot_cost_poly : Bivariate pivotCost := by
  intro n b u v
  have a := arm_cost_poly u v
  have l := (graph_count_poly u).times ((outer_room_poly Calibration.choice u).plus (constant 1))
  have q := (l.plus l).plus (constant 1)
  exact ((a.plus a).plus (((constant 8).times (u.plus (constant 2))).times q)).plus
    ((constant 4).times q)

end Orienteering.Binary
