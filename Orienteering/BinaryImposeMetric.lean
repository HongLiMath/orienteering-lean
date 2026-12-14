import Orienteering.BinaryRedirectOne

namespace Orienteering.Binary

namespace Geometry
open Bits Growth
open Discount.Carve.Band
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k n m b c j i l w h s t u v : Nat} {V : Type}
    {T : Tables V} {I : Instance V} {B x y g β : Rat} {p q : Fraction}
    {a d : Eval Fraction} {z : Eval Bool} {P : Prop}
    {xs ys : List V} {e : V × V} {A : V → Bool}
    {D : V → V → Eval Fraction} {r : V → Eval Fraction} {f : V → Rat}

def impose (D : V → V → Eval Fraction) (w : Nat) (r : V → Eval Fraction)
    (a : Eval Fraction) (vs : List V) : List V → V → V → Eval Fraction
  | [] => D
  | z :: zs => redirect (impose D w r a vs zs) w r a vs z

def distanceWidth (k : Nat) : Nat → Nat
  | 0 => k
  | m+1 => distanceWidth k m+distanceWidth k m+1

def imposeCost (w c j t n : Nat) : Nat → Nat
  | 0 => c
  | m+1 => redirectCost w (imposeCost w c j t n m) j t n

theorem initial_width (k m : Nat) : k ≤ distanceWidth k m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => rw [distanceWidth]; omega

theorem initial_cost (w c j t n m : Nat) : c ≤ imposeCost w c j t n m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => rw [imposeCost,redirectCost];omega

theorem vertices (I : Instance V) (f : V → Rat) (nn : 0 ≤ β) (xs : List V) :
    (Boundary.impose I f β nn xs).vertices = I.vertices := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Distances.impose (d : Distances I k c D) (p : Positions f b j r) (u : Value b t a β)
    (l : distanceWidth k m ≤ w) (h : bandWidth b ≤ w) (s : I.vertices.length ≤ n)
    (nn : 0 ≤ β) (len : xs.length ≤ m) :
    Distances (Boundary.impose I f β nn xs) (distanceWidth k m) (imposeCost w c j t n m)
      (Geometry.impose D w r a I.vertices xs) := by
  induction xs generalizing m with
  | nil =>
    intro x y
    exact (d x y).mono (initial_width k m) (initial_cost ..)
  | cons z zs ih =>
    cases m with
    | zero => simp at len
    | succ m =>
      rw [distanceWidth] at l
      have recd := ih (show distanceWidth k m ≤ w by omega) (Nat.le_of_succ_le_succ len)
      have v := vertices I f nn zs
      have e := recd.redirect p u l h (v ▸ s : (Boundary.impose I f β nn zs).vertices.length ≤ n) nn z
      rw [v] at e
      exact e

end Geometry

end Orienteering.Binary
