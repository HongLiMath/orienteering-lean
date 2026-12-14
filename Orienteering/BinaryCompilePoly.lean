import Orienteering.BinaryJoinArms

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}

open Growth.Completion.Restricted.Series.Loops
variable {j : Nat → Nat}

variable {u v : Nat → Nat}


theorem scale_cost_poly (p : Poly f) : Poly fun i => scaleCost (f i) :=
  let s := p.plus (constant 1)
  (mul_poly s).plus (((constant 12).times s).times s)

theorem round_rate_poly (p : Poly f) : Poly fun i => roundRate (f i) :=
  ((scale_cost_poly p).plus (less_poly (p.plus (constant 1)))).plus (constant 8)

theorem tick_cost_poly (p : Poly f) : Poly fun i => tickCost (f i) :=
  let s := p.plus (constant 1)
  ((scale_cost_poly p).plus (cost_poly s)).plus ((constant 8).times s)

theorem pass_rate_poly (p : Poly f) (q : Poly g) :
    Poly fun i => passRate (f i) (g i) :=
  ((less_poly (p.plus (constant 1))).plus
    ((columns q).times (round_rate_poly p))).plus (constant 16)

theorem copy_rate_poly (p : Poly f) (q : Poly g) :
    Poly fun i => copyRate (f i) (g i) :=
  ((constant 4).times (p.times q)).plus (constant 6)

theorem compile_cost_poly (p : Poly f) (q : Poly g) (l : Poly j) :
    Poly fun i => Binary.compileCost (f i) (g i) (j i) :=
  let a := (tick_cost_poly p).plus (scale_cost_poly p)
  let b := (l.times (pass_rate_poly p q)).plus (constant 1)
  let n := (constant 2).times q
  let c := (n.times (copy_rate_poly n l)).plus (constant 1)
  ((a.plus b).plus c).plus ((constant 8).times ((columns q).plus (constant 1)))

theorem visit_poly (p : Poly f) (q : Poly g) : Poly fun i => visitCost (f i) (g i) :=
  (p.times (q.plus (constant 4))).plus (constant 1)

theorem many_poly (p : Poly f) (q : Poly g) (l : Poly j) :
    Poly fun i => manyCost (f i) (g i) (j i) :=
  (p.times (q.plus ((constant 4).times (l.plus (constant 1))))).plus (constant 1)

theorem radii_cost_poly (p : Poly f) (q : Poly g) (l : Poly j) (a : Poly u) (b : Poly v) :
    Poly fun i => radiiCost (f i) (g i) (j i) (u i) (v i) :=
  let r := (visit_poly l ((constant 32).times (p.plus (constant 1)))).plus (constant 4)
  let t := visit_poly a (compile_cost_poly p q l)
  many_poly b ((r.plus t).plus (constant 4)) a

end Orienteering.Binary
