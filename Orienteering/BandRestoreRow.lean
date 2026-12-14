import Orienteering.BandRestoreOrder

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
namespace Restore
open Wood.Measure
variable {b : Nat}

def rowRoom (k n : Nat) := room (effortBound k (ticks n+1) n) n

def rowCost (k n : Nat) := allCost (rowRoom k n) (mask n) + orderCost (rowRoom k n) (mask n)

theorem row_fits (pin : A x) (lp : 0 ≤ l) (cap : ds.length ≤ 2*k+1) (legal : Z.Legal ds)
    (J : Instance V) :
    let n := J.vertices.length
    let H := arcs (solve J x A l Z ds (ticks n+1))
    Wood.Measure.Fits J H H (Growth.run J A l).periods (rowRoom k n) := by
  intro n H
  let g := Growth.run J A l
  have left := effort_le (J:=J) pin lp (Nat.succ_pos (ticks n)) legal cap
  have len : H.length ≤ effortBound k (ticks n+1) n := by
    refine Nat.le_trans ?_ left
    unfold effort
    dsimp only
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)
  have le : g.periods.length ≤ 3*n := Growth.length_bound J A lp
  have mul : (g.periods.length+1)*n ≤ (3*n+1)*n :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1)
  change Wood.Measure.Fits J H H g.periods _
  unfold rowRoom room editBound
  dsimp only [n] at le len mul ⊢
  constructor <;> omega

theorem row_le (pin : A x) (lp : 0 ≤ l) (rp : 0 ≤ r)
    (cap : ds.length ≤ 2*k+1) (legal : Z.Legal ds) (J : Instance V) (y : V) :
    let n := J.vertices.length
    let H := arcs (solve J x A l Z ds (ticks n+1))
    let K := arcs (solve J x A r Z ds (ticks n+1))
    (assemble (mask n) J x y (Growth.run J A r) K).work +
      (produceOrder (mask n) J x y A H K r).work ≤ rowCost k n := by
  intro n H K
  have h := row_fits pin rp cap legal J
  exact Nat.add_le_add (assemble_le h _ _ _)
    (order_le h (row_fits pin lp cap legal J).second _ _ _)

theorem row_poly (k : Nat) : Poly (rowCost k) := by
  have n := Poly.input
  have t := ticks_poly.plus (constant 1)
  have e := (constant (2*k+1)).times Poly.succ
  have w := e.plus (constant 2)
  have it := t.times (t.times (w.times w))
  have tri := (constant 3).times n
  have b : Poly (fun n => effortBound k (ticks n+1) n) :=
    (it.plus ((it.times e).plus ((tri.times n).times n))).plus tri
  have v := (b.plus n).plus (constant 2)
  have f := ((constant 1).plus v).plus v
  have p : Poly (rowRoom k) :=
    ((n.plus tri).plus (f.plus tri)).plus ((tri.plus (constant 1)).times n)
  have q : Poly mask := ((constant 2).times (tri.plus (constant 2))).plus (constant 4)
  have baseP := ((promote_poly p q).plus (Recovery.recover_poly p)).plus (constant 4)
  have clean := (p.times (((constant 2).times p).plus (constant 9))).plus (constant 1)
  have s := span_poly p ((q.plus ((constant 5).times p)).plus (constant 6))
  exact (all_poly p q).plus ((((baseP.plus ((constant 3).times p)).plus clean).plus s).plus
    (constant 5))

end Restore
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
