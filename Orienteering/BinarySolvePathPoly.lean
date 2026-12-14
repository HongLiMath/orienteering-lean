import Orienteering.BinaryQuotePoly

namespace Orienteering.Binary

namespace Flow
open Bits Poly Growth
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w b c l n j m N : Nat → Nat}
variable {H t i : Nat → Nat}

theorem better_poly (d : Poly b) (u : Poly c) (s : Poly n) :
    Poly fun i => betterCost (b i) (c i) (n i) :=
  let v := s.plus (constant 1)
  let w := (d.plus (constant 1)).times v
  let t := sum_poly w v u
  ((t.plus t).plus (less_poly (w.plus (constant 1)))).plus (constant 8)

theorem read_path_poly (a : Poly k) : Poly fun i => readPathCost (k i) :=
  ((((constant 3).times a).plus (constant 1)).times (a.plus (constant 1))).plus (constant 2)

theorem solve_row_poly (a : Poly k) (d : Poly b) (u : Poly c) (s : Poly n) :
    Poly fun i => solveRowCost (k i) (b i) (c i) (n i) :=
  let r := read_path_poly a
  let z := visit_poly a (r.plus (constant 4))
  let v := (a.times ((better_poly d u s).plus (constant 4))).plus (constant 1)
  ((r.plus z).plus v).plus (constant 6)

theorem solve_poly (a : Poly k) (d : Poly b) (u : Poly c) (s : Poly n) :
    Poly fun i => solveCost (k i) (b i) (c i) (n i) :=
  let v := (constant 2).times (a.plus (constant 1))
  let base := (a.times (v.plus (constant 8))).plus (constant 2)
  let r := visit_poly a (solve_row_poly a d u s)
  ((base.plus (s.times (r.plus (constant 6)))).plus (read_path_poly a)).plus (constant 6)

theorem batch_poly (a : Poly k) (d : Poly b) (u : Poly c) (v : Poly l) (e : Poly m)
    (s : Poly n) (h : Poly H) :
    Poly fun i => batchCost (k i) (b i) (c i) (l i) (m i) (n i) (H i) :=
  let r := solve_poly a (toll_bits_poly d u v e) (quote_poly a d u v e) s
  many_poly h r (s.plus (constant 1))

theorem step_poly (a : Poly k) (d : Poly b) (u : Poly c) (v : Poly l) (e : Poly m)
    (s : Poly n) (h : Poly H) :
    Poly fun i => stepCost (k i) (b i) (c i) (l i) (m i) (n i) (H i) :=
  let r := visit_poly e (adjust_poly a u v (h.times (s.plus (constant 1))))
  ((batch_poly a d u v e s h).plus r).plus (constant 6)

end Flow

end Orienteering.Binary
