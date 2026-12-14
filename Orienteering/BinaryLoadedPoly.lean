import Orienteering.BinaryVaryingSize

namespace Orienteering.Binary

namespace Queries
open Bits Growth Poly
open Growth.Param
open Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation (leftRings rightRings)
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b c N n i m t j H R h w l : Nat → Nat}

theorem dispatch_bound (par : Parameters) (pN : Poly N) (pk : Poly k) :
    Poly fun i => dispatchCost par (k i) (N i) :=
  let z := composed (Evaluation.pair_budget_poly par) pN
  let grid := composed Param.grid_poly pk
  let a := many_poly grid (one_bound par pN pk (Forest.grid_width_poly pk)) z
  let r := ((Movement.grid_poly par pk pN).plus a).plus (constant 6)
  let num := Evaluation.repeated_poly grid z
  let v := (comparisons_poly pk).times ((composed (Evaluation.trace_poly par) pN).plus (constant 1))
  let send := (r.plus (visit_poly num v)).plus (constant 6)
  (many_poly pk send num).plus ((constant 12).times (pk.plus (constant 1)))

def loadedCost (par : Parameters) (N b : Nat) := dispatchCost par (room par N b b) N

theorem loaded_poly (par : Parameters) : Bivariate (loadedCost par) := by
  intro n b p q
  exact dispatch_bound par p (room_bound par p q q)

theorem uniform (par : Parameters) :
    ∃ C d : Nat, ∀ N b, loadedCost par N b ≤ C*(N+b+1)^d :=
  Bivariate.uniform (loaded_poly par)

end Queries

end Orienteering.Binary
