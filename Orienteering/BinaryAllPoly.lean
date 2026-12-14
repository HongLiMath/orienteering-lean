import Orienteering.BinaryMovePoly

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops
variable {j : Nat → Nat}

variable {u v : Nat → Nat}

variable {t r s : Nat → Nat}
open Refine Calibration


theorem pair_cost_poly (z : Poly r) (o : Poly v) (a : Poly f) (d : Poly j)
    (b : Poly u) (c : Poly t) :
    Poly fun i => Binary.pairCost (r i) (v i) (f i) (j i) (u i) (t i) :=
  let w := (constant 8).times (((columns d).plus (constant 1)).plus (constant 1))
  let e := ((Evaluation.space_poly z).plus (Evaluation.space_poly o)).plus b
  ((solve_inner_poly o a d b c).plus w).plus
    (((constant 80).times (a.plus (constant 1))).times (e.plus (constant 1)))

theorem all_cost_poly (z : Poly r) (o : Poly v) (a : Poly f) (d : Poly j)
    (b : Poly u) (c : Poly t) :
    Poly fun i => allCost (r i) (v i) (f i) (j i) (u i) (t i) :=
  let P := Evaluation.space_poly z
  let L := (columns d).plus (constant 1)
  let h := many_poly P (pair_cost_poly z o a d b c) L
  (many_poly P h (P.times L)).plus ((constant 32).times (P.plus (constant 1)))

def subWidth (m N b : Nat) := orderSub m N + subdivisionBits b m

def stateWork (σ : Calibration.Choice) (N b : Nat) :=
  let l := stepsize σ
  let M := innerCap (config σ) (orderSub l N)
  let k := subWidth l N b
  let c := radiusBits b
  netCost (emitBits (orderSub l N) k M) M +
    allCost N (orderSub l N) k (widthSub l N) M c + 16*(c+1)

theorem state_work_poly (σ : Calibration.Choice) : Bivariate (stateWork σ) := by
  intro n b z a
  let l := stepsize σ
  have o := composed (sub_poly l) z
  have m := composed (inner_poly (config σ)) o
  have k := o.plus (subdivision_poly l a)
  have c := Bits.radius_poly a
  have t := (visit_poly m ((constant 32).times ((Bits.emit_poly o k m).plus (constant 1)))).plus
    (constant 4)
  exact (t.plus (all_cost_poly z o k (composed (Evaluation.width_poly l) z) m c)).plus
    ((constant 16).times (c.plus (constant 1)))

end Orienteering.Binary
