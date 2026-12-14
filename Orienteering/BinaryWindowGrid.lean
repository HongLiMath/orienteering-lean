import Orienteering.BinaryWindowChecked

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type}
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}

def top (par : Parameters) (n : Nat) := factor par.M par.F*(n+1)
def scaleAt (par : Parameters) (n : Nat) :=
  Carve.Precision.factor n par.M (4*Growth.Completion.Restricted.Series.Loops.Regions.Search.budget par.M par.K par.C)

/-- Precision for all local metrics and both ends of the parameter grid. -/
def precision (par : Parameters) (n k : Nat) :=
  needed par k+(top par n+(par.C+k))+(par.C+k+scaleAt par n)+
    countAt par n+bookBound par n

theorem enough (par : Parameters) (n k : Nat) :
    Enough par k (precision par n k) :=
  Geometry.enough (by unfold precision; omega)

def grid (par : Parameters) (n k : Nat) (p : Fraction) :=
  let w := precision par n k
  let a := Geometry.times w par.C ⟨p,0⟩
  let limit := Geometry.times w (top par n) a
  let mesh := divideBy w a (scaleAt par n)
  let overhead := 128*(w+1)*(w+1)
  (⟨(limit.out,mesh.out),limit.work+mesh.work+overhead⟩ : Eval _)

def gridCost (w : Nat) :=
  timesCost w (timesCost w 0)+divideByCost w (timesCost w 0)+128*(w+1)*(w+1)

theorem grid_spec (v : Holds k p g) (par : Parameters) (n : Nat) :
    let w := precision par n k
    let r := grid par n k p
    Holds w r.out.1 (ceiling par n g) ∧ Holds w r.out.2 (spacingAt par n g) ∧
      r.work ≤ gridCost w := by
  let w := precision par n k
  have l : top par n+(par.C+k) ≤ w := by unfold w precision; omega
  have t : par.C+k+scaleAt par n ≤ w := by unfold w precision; omega
  have v₀ : Value k 0 ⟨p,0⟩ g := ⟨v,Nat.le_refl 0⟩
  have a := v₀.times (Nat.le_refl par.C) (show par.C+k ≤ w by omega)
  have a₁ := a.times (Nat.le_refl (top par n)) l
  have a₂ := a.divideBy (Nat.le_refl (scaleAt par n)) t
  simp only [grid]
  exact ⟨a₁.number.mono l,a₂.number.mono t,
    Nat.add_le_add_right (Nat.add_le_add a₁.work a₂.work) _⟩

end Windows

end Orienteering.Binary
