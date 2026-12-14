import Orienteering.LeafPromotion
import Orienteering.BandSpliceRecords
import Orienteering.BandGenerateTotal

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
variable {p : Pairs V × Pairs V}

/-- Board representative queries use the same linear scan as in the
growth implementation. Each mask compares two representatives. -/
def mask (n : Nat) := 2*(3*n+2)+4

theorem mask_le (w : Growth.Meter.Board V) (h : w.data.length ≤ n) (u v : V) :
    (Growth.Meter.find u w.data).work + (Growth.Meter.find v w.data).work + 4 ≤ mask n := by
  have l := Growth.Meter.find_work u w.data
  have r := Growth.Meter.find_work v w.data
  unfold mask
  omega

def run (J : Instance V) (B : V → Bool) (l : Rat) (p : Pairs V × Pairs V) :
    Growth.Meter.Result (List (List V × V)) :=
  let g := Growth.Meter.evaluate J B l
  let t := Wood.Measure.promoteRun (mask J.vertices.length) J p.1 p.2 g.out.periods g.out.last
  ⟨t.out,g.work + t.work + 2*J.vertices.length+6⟩

theorem run_eq (J : Instance V) (x y : V) (B : V → Bool) (l : Rat) (p : Pairs V × Pairs V) :
    (run J B l p).out = views J x y B l p.1 p.2 := by
  simp only [run,Growth.Meter.evaluate_eq]
  exact Wood.Measure.promote_eq _ J (plan J (J.d x) x y [] 0 [] p.1) _ _ _

def room (b n : Nat) := n + 3*n + (editBound b n + 3*n) + (3*n+1)*n

def cost (b n : Nat) := Growth.Meter.limit n +
  Wood.Measure.promoteLimit (room b n) (mask n) + 2*n+6

theorem run_le (lp : 0 ≤ l) (J : Instance V) (A : V → Bool)
    {b : Nat} (len : inspect p ≤ editBound b J.vertices.length) :
    (run J A l p).work ≤ cost b J.vertices.length := by
  let n := J.vertices.length
  let g := Growth.run J A l
  have le : g.periods.length ≤ 3*n := Growth.length_bound J A lp
  have mul : (g.periods.length + 1)*n ≤ (3*n+1)*n :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1)
  change inspect p ≤ editBound b n at len
  unfold inspect at len
  have ready : Wood.Measure.Fits J p.1 p.2 g.periods (room b n) := by
    unfold room
    dsimp only [n] at le len mul ⊢
    constructor <;> omega
  simp only [run,Growth.Meter.evaluate_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Growth.Meter.evaluate_bound J A lp) (Wood.Measure.promote_le ready _ _)) _) _

theorem cost_poly {f : Nat → Nat} (b : Poly f) : Poly (fun n => cost (f n) n) := by
  have n := Poly.input
  have tri := (constant 3).times n
  have w := (b.plus n).plus (constant 2)
  have e := ((constant 1).plus w).plus w
  have r : Poly (fun n => room (f n) n) :=
    ((n.plus tri).plus (e.plus tri)).plus ((tri.plus (constant 1)).times n)
  have a : Poly mask := ((constant 2).times (tri.plus (constant 2))).plus (constant 4)
  exact ((Growth.Meter.limit_poly.plus (Wood.Measure.promote_poly r a)).plus
    ((constant 2).times n)).plus (constant 6)
end Metered

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
