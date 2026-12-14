import Orienteering.BandCalls

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Program Poly
variable [DecidableEq V]

def inspected (I : Instance V) (a b : V) (B : Rat) :=
  work I a b B +
    Param.visits (fun z : V × V =>
      Param.visits (perRadius chosen I z.1) (Grid.radii I)) (queries I a b)

def workLimit (n : Nat) :=
  chosen.combinedLimit n + n*2*(n*n*oneBound chosen n)

theorem work_le (I : Instance V) (x y : V) (B : Rat) :
    work I x y B ≤ workLimit I.vertices.length := by
  apply Nat.add_le_add (chosen.combined_le I x y B)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Grid.radius_count I))
  exact fun R _ => one_le_bound chosen I z.1 z.2 R

/-- A single bound for network scans, generation of the window tables
and the calls at all consecutive multipliers. This does not count
the cost of computing one tree, one flow or one interpolation. -/
theorem uniform_inspections :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      inspected I a b B ≤ C*(I.vertices.length+1)^d := by
  have workPoly : Poly workLimit :=
    chosen.combinedLimit_poly.plus ((input.times (constant 2)).times
      ((input.times input).times (one_poly chosen)))
  have trials := (input.times (constant 2)).times
    ((input.times input).times (radiusBound_poly chosen))
  obtain ⟨C,d,h⟩ := workPoly.plus trials
  refine ⟨C,d,?_⟩
  intro V _ I x y B
  refine Nat.le_trans (Nat.add_le_add (work_le I x y B) ?_) (h _)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I x y))
  intro z _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Grid.radius_count I))
  exact fun R _ => perRadius_le chosen I z.1 R

end Orienteering.Discount.Carve.Band
