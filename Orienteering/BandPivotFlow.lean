import Orienteering.BandPivotPaid
import Orienteering.RecoveryFraction

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
namespace Metered
open Refine Poly
namespace Flow
open Recovery.Fraction

def capacity (n : Nat) := 3*n*n
def query (n : Nat) := 2 * mask n + 24

def beginRow (J : Instance V) (x : V) (Z : Zone V) (ds : Pairs V)
    (h : Nat) (g : Growth.Record V) :=
  let bs := Zone.pool J Z g.periods ds
  let n := J.vertices.length
  let L := Zone.limit ds.length n h (cap J x) bs
  compute J (Zone.charged J Z L) (query n) (capacity n) bs ds h

/-- Resume at integral rounding with exactly the edge occurrences
returned by the timed fractional calculation, in their original order. -/
def finishRow (J : Instance V) (x : V) (Z : Zone V) (ds : Pairs V)
    (h : Nat) (g : Growth.Record V) :=
  let bs := Zone.pool J Z g.periods ds
  let n := J.vertices.length
  let L := Zone.limit ds.length n h (cap J x) bs
  let tree : Wood V := ⟨g.last.rep,Growth.edges g⟩
  let es := (beginRow J x Z ds h g).out
  let f := integralize J tree (residual (Zone.charged J Z L) bs)
    Prod.fst es.zipIdx bs (fun _ => Discount.amount (iterations ds n h))
  pairPaths f ds

theorem finish_eq (J : Instance V) (x : V) (Z : Zone V) (ds : Pairs V)
    (h : Nat) (g : Growth.Record V) :
    finishRow J x Z ds h g = Shared.routeFrom J x Z ds h g := by
  simp only [finishRow,beginRow,compute_eq,Shared.routeFrom,Discount.flow]

def rate (J : Instance V) (x : V) (A : V → Bool) (Z : Zone V) (ds : Pairs V)
    (h : Nat) (l : Rat) :=
  (beginRow J x Z ds h (Growth.run J A l)).work

def cost (k n : Nat) := Recovery.Fraction.budget n (query n) (capacity n) (2*k+1) (ticks n+1)

theorem rate_le (J : Instance V) (Z : Zone V) (pin : A x) (pos : 0 ≤ l)
    (len : ds.length ≤ 2*k+1) :
    rate J x A Z ds (ticks J.vertices.length+1) l ≤ cost k J.vertices.length := by
  have sz : (Zone.pool J Z (Growth.run J A l).periods ds).length ≤ capacity J.vertices.length :=
    Nat.le_trans (List.length_filter_le ..) (eligible_bounds (record J A pos).1 pin (cap_bound J x) ds).1
  exact compute_le _ _ _ len sz

theorem cost_poly (k : Nat) : Poly (cost k) := by
  have t := (constant 3).times input
  have a := ((constant 2).times (t.plus (constant 2))).plus (constant 4)
  exact budget_poly (((constant 2).times a).plus (constant 24)) (t.times input)
    (constant (2*k+1)) (ticks_poly.plus (constant 1))

end Flow
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
