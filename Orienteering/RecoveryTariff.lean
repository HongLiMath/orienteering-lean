import Orienteering.RecoveryDirection

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth.Meter Poly
variable {V E : Type} [DecidableEq V] [DecidableEq E] {I : Instance V}
  {es : List E} {ends : E → V × V} {w f : E → Rat} {z : Discount.State V E}
  {n m k h j a : Nat}

open Growth.Param.Wood.Measure

/-- j bounds a single mask, endpoint, or residual cost query.
Both the weight table and the circulation list have length at most n. -/
def access (n j : Nat) := 5*readCost n + 4*j + 32
def massCost (n j : Nat) := spanWork n (access n j)
def findCost (n j : Nat) := spanWork n (massCost n j + 4) + 2
def contractCost (n j : Nat) :=
  spanWork n (access n j) + 2*spanWork n (spanWork n (2*j+6)+3)+6

/-- The first two sums evaluate the derivative. Limits consist of two
maps over edges and one over blocks. The step size is evaluated before
the final map so that every entry in the cache uses the same scalar. -/
def moveCost (n j : Nat) :=
  let u := massCost n j
  let b := spanWork n (2*u+12)
  (u+b) + (2*u+b) + 16*(n+n+n+1) + u + 24

def stepCost (n j : Nat) :=
  findCost n j + contractCost n j + seekCost n j + moveCost n j + 14

theorem step_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => stepCost (f n) (g n)) := by
  have r := ((constant 6).times p).plus (constant 6)
  have t := (((constant 5).times r).plus ((constant 4).times q)).plus (constant 32)
  have u := span_poly p t
  have b := span_poly p (((constant 2).times u).plus (constant 12))
  have cut := (span_poly p (u.plus (constant 4))).plus (constant 2)
  have test := span_poly p (((constant 2).times q).plus (constant 6))
  have shrink := (u.plus ((constant 2).times (span_poly p (test.plus (constant 3))))).plus (constant 6)
  have step := (constant 16).times (((p.plus p).plus p).plus (constant 1))
  have move := ((((u.plus b).plus (((constant 2).times u).plus b)).plus step).plus u).plus
    (constant 24)
  exact ((((cut.plus shrink).plus (seek_poly p q)).plus move).plus (constant 14))

end Orienteering.Discount.Recovery.Rounding
