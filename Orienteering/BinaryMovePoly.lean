import Orienteering.BinaryAllStates

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops
variable {j : Nat → Nat}

variable {u v : Nat → Nat}

variable {t r s : Nat → Nat}
open Refine Calibration


theorem potential_poly (a : Poly f) (b : Poly g) (c : Poly j) :
    Poly fun i => potentialCost (f i) (g i) (j i) :=
  let d := read_poly a
  (((d.plus d).plus ((add_poly (b.plus (constant 1))).plus (constant 2)))).plus
    ((constant 32).times (c.plus (constant 2)))

theorem move_cost_poly (a : Poly f) (b : Poly g) (c : Poly j) :
    Poly fun i => moveCost (f i) (g i) (j i) :=
  let d := potential_poly a b c
  let w := add_poly (b.plus (constant 1))
  let l := (constant 32).times (((c.plus c).plus c).plus (constant 1))
  (visit_poly c ((((d.plus d).plus w).plus (w.plus (constant 2))).plus l)).plus (constant 4)

theorem inner_rows_poly (a : Poly f) (b : Poly g) (d : Poly j) (c : Poly u) :
    Poly fun i => innerRowsCost (f i) (g i) (j i) (u i) :=
  let l := c.plus (constant 2)
  let h := (l.plus (columns d)).plus (((constant 2).times d).times l)
  (((move_cost_poly a b c).plus (compile_cost_poly b d l)).plus
    (run_poly b h)).plus (constant 8)

theorem book_width_poly (o : Poly v) (a : Poly f) (d : Poly j) (b : Poly u) (c : Poly t) :
    Poly fun i => bookWidth (v i) (f i) (j i) (u i) (t i) :=
  let z := shifted_poly a (Bits.emit_poly o a b)
  (z.plus (Bits.compiled_poly z d b)).plus ((columns d).plus (c.plus ((constant 7).plus d)))

theorem project_poly (d : Poly j) (b : Poly u) :
    Poly fun i => projectCost (j i) (u i) :=
  let l := (columns d).plus (constant 1)
  let h := Evaluation.path_poly (b.plus (constant 2)) d
  (visit_poly l ((constant 8).times (h.plus (constant 1)))).plus
    ((constant 8).times (l.plus (constant 1)))

theorem solve_inner_poly (o : Poly v) (a : Poly f) (d : Poly j) (b : Poly u) (c : Poly t) :
    Poly fun i => solveInnerCost (v i) (f i) (j i) (u i) (t i) :=
  let y := inner_rows_poly a (book_width_poly o a d b c) d b
  ((y.plus ((constant 4).times (a.plus (constant 1)))).plus (project_poly d b)).plus (constant 6)

end Orienteering.Binary
