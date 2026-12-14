import Orienteering.BinaryOfferPoly

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops
variable {j : Nat → Nat}

variable {u v : Nat → Nat}

variable {t r s : Nat → Nat}
open Refine Calibration


theorem nested_time_poly (a : Poly f) (b : Poly g) :
    Poly fun i => nestedCost (f i) (g i) :=
  (visit_poly a (find_time_poly a)).plus ((constant 32).times (b.plus (constant 1)))

theorem assemble_time_poly (a : Poly f) (b : Poly g) (d : Poly j) (h : Poly u) :
    Poly fun i => assembleCost (f i) (g i) (j i) (u i) :=
  let q := visit_poly h (nested_time_poly a b)
  let w := walk_width_poly a d
  (q.plus (visit_poly h (offer_time_poly a w b d))).plus ((constant 8).times (b.plus (constant 1)))

theorem left_time_poly (a : Poly f) : Poly fun i => leftCost (f i) :=
  let w := ((a.plus a).plus (constant 1)).plus (constant 1)
  let d := (constant 3).times (read_poly a)
  ((d.plus ((constant 2).times (add_poly w))).plus (less_poly w)).plus (constant 10)

theorem border_time_poly (a : Poly f) : Poly fun i => borderCost (f i) :=
  let u := Evaluation.space_poly a
  (visit_poly u ((visit_poly a (left_time_poly a)).plus (constant 4))).plus
    ((constant 32).times (u.plus (constant 1)))

theorem fixed_time_poly (a : Poly f) (b : Poly g) (h : Poly u) :
    Poly fun i => Binary.fixedCost (f i) (g i) (u i) :=
  let p := ((constant 64).times (a.plus (constant 1))).times ((a.times a).plus (constant 1))
  let q := p.times (((Evaluation.space_poly a).plus b).plus (constant 1))
  let r := ((constant 32).times ((b.times b).plus (constant 1))).times (b.plus (constant 1))
  (q.plus r).plus ((constant 16).times (h.plus (constant 1)))

theorem prepare_time_poly (a : Poly f) (b : Poly g) (h : Poly u) (d : Poly j) :
    Poly fun i => prepareCost (f i) (g i) (u i) (j i) :=
  (((border_time_poly a).plus (fixed_time_poly a b h)).plus
    (assemble_time_poly a b d h)).plus (constant 8)

end Orienteering.Binary
