import Orienteering.BandWindowTotal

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

/-- Jobs on the same grid may have different vertex types and sizes. -/
def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (peak f n) (f (n+1))

theorem peak_le (p : Poly T) : Poly (peak T) := by
  obtain ⟨c,k,h⟩ := p
  refine ⟨c,k,?_⟩
  intro n
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rw [peak]
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_succ _) _)),h _⟩

theorem under_peak (f : Nat → Nat) (h : m ≤ n) : f m ≤ peak f n := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact Nat.le_refl _
  | succ n ih =>
    rw [peak]
    by_cases eq : m = n+1
    · subst m; exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def oneCost (n : Nat) :=
  (n+1)*(peak sampleCost n+2)+1+20*pointCount n+12*(n+1)+12

theorem point_poly : Poly pointCount :=
  ((input.times Poly.succ).plus input).plus (Poly.succ.times test_poly)

theorem oneCost_poly : Poly oneCost :=
  ((((Poly.succ.times ((peak_le sampleCost_poly).plus (constant 2))).plus (constant 1)).plus
    ((constant 20).times point_poly)).plus ((constant 12).times Poly.succ)).plus (constant 12)

theorem one_le (size : J.vertices.length ≤ n) (tick : m ≤ n) (A : V → Bool)
    (pos : 0 ≤ l) (d η : Rat) :
    (PriceGrid.collect J A l d η m).work ≤ oneCost n := by
  have row := under_peak sampleCost size
  have t : testCount J.vertices.length ≤ testCount n :=
    Nat.add_le_add size (Nat.mul_le_mul size size)
  have q := Nat.succ_le_succ tick
  have cnt : PriceGrid.count J.vertices.length m ≤ pointCount n :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul size q) size) (Nat.mul_le_mul q t)
  exact Nat.le_trans (PriceGrid.collect_le J A pos d η m)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul q (Nat.add_le_add_right row _)) _) (Nat.mul_le_mul_left _ cnt))
        (Nat.mul_le_mul_left _ q)) _)

end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
