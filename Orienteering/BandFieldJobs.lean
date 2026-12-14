import Orienteering.BandFieldPorts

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

/-- The grid is common to all the fields. Charge a complete
recomputation even when consecutive queries share that grid. -/
def runJob (jobs : List Job) (d η : Rat) (m : Nat) (j : Job) :=
  let g := table jobs d η m
  let s := @Windows.collectPairs j.U j.eq j.data j.keep (neighbors g.out)
  Meter.Result.mk s.out (g.work+s.work+8*g.out.length+5)

theorem runJob_eq (jobs : List Job) (d η : Rat) (m : Nat) (j : Job) :
    (runJob jobs d η m j).out = (neighbors (Param.grid jobs d η m)).map
      (@Windows.capture j.U j.eq j.data j.keep) := by
  simp only [runJob,Windows.pairs_eq,table_eq]

def jobCost (n : Nat) := amount n+(gridCount n*peak Windows.pairCost n+1)+8*gridCount n+5

theorem jobCost_poly : Poly jobCost :=
  ((amount_poly.plus ((grid_poly.times (peak_le Windows.pairCost_poly)).plus (constant 1))).plus
    ((constant 8).times grid_poly)).plus (constant 5)

theorem runJob_le (size : Size jobs m n) (d η : Rat) (j : Job) (mem : j ∈ jobs) :
    (runJob jobs d η m j).work ≤ jobCost n := by
  let ls := Param.grid jobs d η m
  have ok : ∀ p ∈ neighbors ls, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    rintro ⟨l,r⟩ h
    obtain ⟨le,re⟩ := ends (neighbor_pair.mp h)
    exact ⟨grid_nonneg l le,grid_nonneg r re⟩
  have bound := grid_count size d η
  have pairs := @Windows.pairs_le j.U j.eq j.data j.keep _ ok
  have v := under_peak Windows.pairCost (size.order j mem)
  have p := Nat.le_trans (neighbor_length ls) bound
  simp only [runJob,table_eq,jobCost]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (table_le size d η)
    (Nat.le_trans pairs (Nat.add_le_add_right (Nat.mul_le_mul p v) _)))
      (Nat.mul_le_mul_left _ bound)) _

def everyJob (jobs : List Job) (d η : Rat) (m : Nat) :=
  Param.visits (fun j => (runJob jobs d η m j).work) jobs

theorem everyJob_le (size : Size jobs m n) (d η : Rat) :
    everyJob jobs d η m ≤ n*jobCost n :=
  Nat.le_trans (Param.visits_bound (runJob_le size d η)) (Nat.mul_le_mul_right _ size.jobs)

end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
