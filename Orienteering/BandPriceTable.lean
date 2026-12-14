import Orienteering.PricePoints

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
namespace Prices
open Growth.Param.PriceGrid
/-- One job is used for each chosen list of demands. The work for the
radius and the top boundary is paid once per table. -/
def table (J : Instance V) (A : V → Bool) (x : V) (m : Nat) : Growth.Meter.Result (List Rat) :=
  let d := cap J x
  let up := top d [job J A]
  let p := PriceGrid.collect J A up d (d/((m+1:Nat):Rat)) (m+1)
  let r := PriceGrid.arrange up p.out
  ⟨r.out,p.work+r.work+32*J.vertices.length+26⟩

def amount (n j : Nat) := collectCost n j+orderCost (PriceGrid.count n j)+32*n+26

theorem table_eq (J : Instance V) (A : V → Bool) (x : V) (m : Nat) :
    (table J A x m).out = rates J A x m := by
  simp only [table,PriceGrid.arrange_eq,PriceGrid.collect_eq,rates,Param.grid,Param.allPoints,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,Job.points,job]

theorem table_le (J : Instance V) (A : V → Bool) (x : V) (m : Nat) :
    (table J A x m).work ≤ amount J.vertices.length (m+1) := by
  let d := cap J x
  let up := top d [job J A]
  let η := d/((m+1:Nat):Rat)
  have b := PriceGrid.collect_le J A (top_nonnegative d [job J A]) d η (m+1)
  have size : (PriceGrid.collect J A up d η (m+1)).out.length ≤ PriceGrid.count J.vertices.length (m+1) :=
    by rw [PriceGrid.collect_eq]; exact PriceGrid.points_length ..
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add b (PriceGrid.arrange_le up size)) _) _

theorem amount_poly {j : Nat → Nat} (p : Poly j) : Poly (fun n => amount n (j n)) := by
  have m := p.plus (constant 1)
  have size : Poly (fun n => PriceGrid.count n (j n)) :=
    ((input.times m).plus input).plus (m.times test_poly)
  have scan : Poly (fun n => collectCost n (j n)) :=
    ((((m.times (sampleCost_poly.plus (constant 2))).plus (constant 1)).plus
      ((constant 20).times size)).plus ((constant 12).times m)).plus (constant 12)
  have sort : Poly (fun n => orderCost (PriceGrid.count n (j n))) :=
    (((size.times (((constant 5).times size).plus (constant 8))).plus (constant 2)).plus
      ((constant 12).times size)).plus (constant 8)
  exact ((scan.plus sort).plus ((constant 32).times input)).plus (constant 26)
end Prices
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
