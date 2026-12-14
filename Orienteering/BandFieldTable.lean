import Orienteering.BandFieldCollect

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
namespace Fields
open Growth.Completion.Restricted.Series Growth.Cuts Growth.Param.PriceGrid
variable {jobs : List Job} {d : Rat} {T : Nat → Nat}

/-- Every job uses the maximum computed over the entire list.
Only the concatenated breakpoints are sorted. -/
def table (jobs : List Job) (d η : Rat) (m : Nat) : Meter.Result (List Rat) :=
  let u := top d jobs
  let p := concatenate u d η m jobs
  let g := PriceGrid.arrange u p.out
  ⟨g.out,p.work+g.work+Param.visits (fun j => 16*j.data.vertices.length+10) jobs+9⟩

def amount (n : Nat) :=
  n*scanCost n+1+orderCost (n*pointCount n)+n*(16*n+10)+9

theorem amount_poly : Poly amount :=
  ((((input.times scan_poly).plus (constant 1)).plus
    (composed orderCost_poly (input.times point_poly))).plus
    (input.times (((constant 16).times input).plus (constant 10)))).plus (constant 9)

theorem table_eq (jobs : List Job) (d η : Rat) (m : Nat) :
    (table jobs d η m).out = Param.grid jobs d η m := by
  simp only [table,PriceGrid.arrange_eq,concatenate_eq,Param.grid,allPoints]

theorem table_le (size : Size jobs m n) (d η : Rat) :
    (table jobs d η m).work ≤ amount n := by
  let u := top d jobs
  have scan := concatenate_le size.ticks (top_nonnegative d jobs) d η size.order
  have count : (concatenate u d η m jobs).out.length ≤ n*pointCount n := by
    rw [concatenate_eq]
    refine Nat.le_trans (flat_jobs ?_) (Nat.mul_le_mul_right _ size.jobs)
    intro j mem
    exact @point_count j.U j.eq j.data n m (size.order j mem) size.ticks j.keep _ _ _
  have visit : Param.visits (fun j => 16*j.data.vertices.length+10) jobs ≤ n*(16*n+10) := by
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ size.jobs)
    exact fun j mem => Nat.add_le_add_right (Nat.mul_le_mul_left _ (size.order j mem)) _
  have base := Nat.le_trans scan (Nat.add_le_add_right (Nat.mul_le_mul_right _ size.jobs) _)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add base (PriceGrid.arrange_le u count)) visit) _

end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
