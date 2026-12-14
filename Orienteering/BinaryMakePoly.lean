import Orienteering.BinaryCompilePoly

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops
variable {j : Nat → Nat}

variable {u v : Nat → Nat}


theorem step_cost_poly (p : Poly f) (w : Poly g) :
    Poly fun i => stepCost (f i) (g i) :=
  (((constant 3).times (read_poly p)).plus
    ((constant 2).times (add_poly (w.plus (constant 1))))).plus (constant 12)

theorem proposal_cost_poly (p : Poly f) (w : Poly g) (l : Poly j) :
    Poly fun i => proposalCost (f i) (g i) (j i) :=
  let r := read_poly p
  let c := less_poly (w.plus (constant 1))
  let a := (((r.plus r).plus c).plus (constant 4)).plus (step_cost_poly p w)
  let b := (a.plus (c.plus (constant 2))).plus ((p.times (collect_poly p)).plus (constant 1))
  (b.plus ((l.times (round_rate_poly w)).plus (constant 1))).plus
    ((constant 16).times (p.plus (constant 1)))

theorem direct_cost_poly (p : Poly f) (w : Poly g) (l : Poly j) :
    Poly fun i => Binary.directCost (f i) (g i) (j i) :=
  let s := l.plus (constant 1)
  let a := many_poly s (many_poly s (proposal_cost_poly p w (columns l)) (constant 1)) s
  let b := (l.times (copy_rate_poly l (s.times s))).plus (constant 1)
  let c := (((tick_cost_poly w).plus a).plus b).plus (cost_poly (w.plus (constant 1)))
  (c.plus ((p.times (collect_poly p)).plus (constant 1))).plus
    ((constant 16).times (((columns l).plus l).plus (constant 2)))

theorem register_width_poly : Bivariate registerWidth := by
  intro n k p q
  have base := outer_width_poly Calibration.choice p q
  have a := p.plus (constant 1)
  have b := Bits.radius_poly q
  exact ((base.plus b).plus (width_poly q)).plus
    ((columns a).plus (b.plus ((constant 7).plus a)))

theorem make_poly : Bivariate makeCost := by
  intro n k p q
  have w := register_width_poly p q
  have sq := p.times p
  have l := p.plus (constant 1)
  have r := (many_poly p (visit_poly p (step_cost_poly q w)) p).plus ((constant 4).times l)
  have d := visit_poly sq (direct_cost_poly q w l)
  have f := radii_cost_poly w l (composed (network_poly Calibration.choice) p) sq sq
  exact ((r.plus d).plus f).plus ((constant 4).times (sq.plus (constant 1)))

theorem arm_work_poly : Bivariate armWork := by
  intro n k p q
  have b := batch_poly (register_width_poly p q) (outer_room_poly Calibration.choice p)
    (graph_count_poly p)
  exact ((make_poly p q).plus b).plus (constant 6)

theorem pivot_work_poly : Bivariate pivotWork := by
  intro n k p q
  have a := arm_work_poly p q
  have l := (graph_count_poly p).times ((outer_room_poly Calibration.choice p).plus (constant 1))
  have z := (l.plus l).plus (constant 1)
  exact ((a.plus a).plus (((constant 8).times (p.plus (constant 2))).times z)).plus
    ((constant 4).times z)

end Orienteering.Binary
