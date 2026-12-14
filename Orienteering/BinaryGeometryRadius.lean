import Orienteering.BinaryGeometryFocus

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
open Growth.Completion.Restricted.Series.Loops (focused retract)
variable {test : V → Eval Bool} {o x₀ y₀ : V} {par : Parameters}

def sampleWidth (par : Parameters) (k : Nat) := k+depth par.M par.K par.C

def sample (par : Parameters) (w : Nat) (a : Eval Fraction) :=
  divideBy w a (depth par.M par.K par.C)

theorem sample_value (d : Value k c a g) (l : sampleWidth par k ≤ w) :
    Value (sampleWidth par k) (divideByCost w c) (sample par w a)
      (sampleTime par.M par.K par.C g) :=
  d.divideBy (Nat.le_refl _) l

def reachWidth (par : Parameters) (k : Nat) :=
  k+32+sampleWidth par k+1+(par.K+k)+1+(4+k)+1

def reachCost (w c : Nat) :=
  let u := divideByCost w c
  let t := timesCost w c
  sumCost w (sumCost w (sumCost w u u) t) t

def radius (par : Parameters) (w : Nat) (a : Eval Fraction) :=
  let u := plus w (divideBy w a 32) (sample par w a)
  plus w (plus w u (times w par.K a)) (times w 4 a)

theorem radius_value (d : Value k c a g) (l : reachWidth par k ≤ w) :
    Value (reachWidth par k) (reachCost w c) (radius par w a) (reach par g) := by
  unfold reachWidth at l
  have a₁ := d.divideBy (Nat.le_refl 32) (show k+32 ≤ w by omega)
  have a₂ := sample_value d (show sampleWidth par k ≤ w by omega)
  have a₃ := d.times (Nat.le_refl par.K) (show par.K+k ≤ w by omega)
  have a₄ := d.times (Nat.le_refl 4) (show 4+k ≤ w by omega)
  have h := a₁.plus a₂ (show k+32+sampleWidth par k+1 ≤ w by omega)
  have p := h.plus a₃ (show k+32+sampleWidth par k+1+(par.K+k)+1 ≤ w by omega)
  exact p.plus a₄ l

end Geometry

end Orienteering.Binary
