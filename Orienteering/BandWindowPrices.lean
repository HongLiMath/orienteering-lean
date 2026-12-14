import Orienteering.BandArrivalPairPaid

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
namespace Windows
open Scales Growth.Completion.Restricted.Series.Landmarks
variable {q E slots extra : Nat}

/-- The local grid has an independent limit, mesh and number of
ticks. It is also used for jobs on subdivided vertices. -/
def makeGrid (J : Instance V) (A : V → Bool) (d η : Rat) (m : Nat) :
    Growth.Meter.Result (List Rat) :=
  let up := top d [job J A]
  let p := PriceGrid.collect J A up d η m
  let r := PriceGrid.arrange up p.out
  ⟨r.out,p.work+r.work+32*J.vertices.length+26⟩

theorem grid_eq (J : Instance V) (A : V → Bool) (d η : Rat) (m : Nat) :
    (makeGrid J A d η m).out = Param.grid [job J A] d η m := by
  simp only [makeGrid,PriceGrid.arrange_eq,PriceGrid.collect_eq,Param.grid,Param.allPoints,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,Job.points,job]

theorem grid_le (J : Instance V) (A : V → Bool) (d η : Rat) (m : Nat) :
    (makeGrid J A d η m).work ≤ Prices.amount J.vertices.length m := by
  let up := top d [job J A]
  have b := PriceGrid.collect_le J A (top_nonnegative d [job J A]) d η m
  have size : (PriceGrid.collect J A up d η m).out.length ≤ PriceGrid.count J.vertices.length m :=
    by rw [PriceGrid.collect_eq]; exact PriceGrid.points_length ..
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add b (PriceGrid.arrange_le up size)) _) _

end Windows
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
