import Orienteering.BandIntegerCall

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
namespace Integral
open Recovery.Rounding Wood.Measure

def fee (k h n : Nat) := Recovery.Rounding.cost (width k h n) (query n)

theorem convert_le (J : Instance V) (Z : Zone V) (pin : A x) (lp : 0 ≤ l) (h : Nat)
    (len : ds.length ≤ 2*k+1) :
    (convert k J x Z ds h (Growth.run J A l)).work ≤ fee k h J.vertices.length := by
  let n := J.vertices.length
  let g := Growth.run J A l
  have sz := initial_size J x Z h g len
  have blocks : (Zone.pool J Z g.periods ds).length ≤ Flow.capacity n :=
    Nat.le_trans (List.length_filter_le ..) (eligible_bounds (record J A lp).1 pin (cap_bound J x) ds).1
  have links : (Growth.edges g).length ≤ 3*n :=
    Nat.le_trans (List.length_filterMap_le ..) (Growth.length_bound J A lp)
  have v : n ≤ width k h n := by unfold width; omega
  have t : (Growth.edges g).length ≤ width k h n := by unfold width; omega
  have fuel := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add blocks sz)) 1
  unfold convert fee
  exact round_le v t (Nat.le_trans fuel (Nat.le_add_left ..)) _ _ _ _

theorem fee_poly (k : Nat) : Poly (fun n => fee k (ticks n+1) n) := by
  have d := constant (2*k+1)
  have e := d.times Poly.succ
  have w := e.plus (constant 2)
  have t := ticks_poly.plus (constant 1)
  have i := (t.times (t.times (w.times w))).times e
  have tri := (constant 3).times input
  have b := tri.times input
  have raw := i.plus (b.times input)
  have full := (input.plus tri).plus (((constant 2).times (b.plus raw)).plus (constant 1))
  have a := ((constant 2).times (tri.plus (constant 2))).plus (constant 4)
  have u := ((constant 2).times a).plus (constant 24)
  have q := (u.plus (span_poly b (((constant 2).times u).plus (constant 20)))).plus (constant 12)
  exact Recovery.Rounding.cost_poly full q

end Integral
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
