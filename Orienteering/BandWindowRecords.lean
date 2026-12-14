import Orienteering.BandWindowPairs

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

def records (J : Instance V) (A : V → Bool) (d η : Rat) (m : Nat) :
    Growth.Meter.Result (List ((Rat × Rat) × Record V × Record V)) :=
  let g := makeGrid J A d η m
  let ps := collectPairs J A (neighbors g.out)
  ⟨ps.out,g.work+ps.work+8*g.out.length+5⟩

def recordCost (n m : Nat) :=
  Prices.amount n m + (Precision.limitCount n m * pairCost n+1) + 8*Precision.limitCount n m+5

theorem recordCost_poly {j : Nat → Nat} (p : Poly j) :
    Poly fun n => recordCost n (j n) := by
  have t := Precision.limit_poly p
  exact (((Prices.amount_poly p).plus ((t.times pairCost_poly).plus (constant 1))).plus
    ((constant 8).times t)).plus (constant 5)

theorem records_eq (J : Instance V) (A : V → Bool) (d η : Rat) (m : Nat) :
    (records J A d η m).out =
      (neighbors (Param.grid [job J A] d η m)).map (capture J A) := by
  simp only [records,pairs_eq,grid_eq]

theorem records_le (J : Instance V) (A : V → Bool) (d η : Rat) (m : Nat) :
    (records J A d η m).work ≤ recordCost J.vertices.length m := by
  let ls := Param.grid [job J A] d η m
  have ok : ∀ p ∈ neighbors ls, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    rintro ⟨l,r⟩ mem
    obtain ⟨le,re⟩ := ends (neighbor_pair.mp mem)
    exact ⟨grid_nonneg l le,grid_nonneg r re⟩
  have size := Precision.limit_count J A d η m
  have pairs := pairs_le J A _ ok
  have bound := Nat.le_trans (neighbor_length ls) size
  simp only [records,grid_eq,recordCost]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (grid_le ..)
    (Nat.le_trans pairs (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _)))
      (Nat.mul_le_mul_left _ size)) _

end Windows
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
