import Orienteering.BinaryWindowRun

namespace Orienteering.Binary

namespace Catalog
open Bits Growth Geometry
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type}
    {I J : Instance V} {T U : Tables V} {B g β η ρ x y r L : Rat} {p q a : Fraction}
    {xs ys zs flags vs : List V} {A φ : V → Bool} {orig u v z : V}
    {js : List Forest.InputJob} {ps : List Param.Job} {par : Parameters}
    {rs : List Fraction} {prices : List Rat} {us : List (List V)} {fs : List (V → Bool)}
    {guess : Guess V}

def sampleWidth (k : Nat) := k+k+1+2

def midpoint (k : Nat) (z : Fraction × Fraction) :=
  let w := sampleWidth k
  divideBy w (Geometry.plus w ⟨z.1,0⟩ ⟨z.2,0⟩) 2

def midpointCost (k : Nat) :=
  divideByCost (sampleWidth k) (sumCost (sampleWidth k) 0 0)

theorem midpoint_spec {z : Fraction × Fraction} {e : Rat × Rat} (h : Forest.Two k z e) :
    Holds (sampleWidth k) (midpoint k z).out ((e.1+e.2)/2) ∧
      (midpoint k z).work ≤ midpointCost k := by
  have a₀ : Value k 0 ⟨z.1,0⟩ e.1 := ⟨h.1,Nat.le_refl 0⟩
  have a₁ : Value k 0 ⟨z.2,0⟩ e.2 := ⟨h.2,Nat.le_refl 0⟩
  have t := a₀.plus a₁ (show k+k+1 ≤ sampleWidth k from Nat.le_add_right ..)
  have b := t.divideBy (Nat.le_refl 2) (Nat.le_refl (sampleWidth k))
  exact ⟨b.number,b.work⟩

theorem raise (d : Paired (Holds k) rs prices) :
    Paired (Holds (sampleWidth k)) rs prices := by
  induction d with
  | nil => exact .nil
  | cons p _ ih => exact .cons (p.mono (by unfold sampleWidth; omega)) ih

end Catalog

end Orienteering.Binary
