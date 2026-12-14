import Orienteering.BinaryGeometryValues

namespace Orienteering.Binary

namespace Geometry
open Bits Growth
open Discount.Carve.Band
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k n m b c j i l w h s t u v : Nat} {V : Type} [DecidableEq V]
    {T : Tables V} {I : Instance V} {B x y g β : Rat} {p q : Fraction}
    {a d : Eval Fraction} {z : Eval Bool} {P : Prop}
    {xs ys : List V} {e : V × V} {A : V → Bool}
    {D : V → V → Eval Fraction} {r : V → Eval Fraction} {f : V → Rat}

def asNumber (w i : Nat) : Eval Fraction := ⟨input w i,unaryCost w⟩

theorem number_value (e : i ≤ n) (h : n ≤ w) :
    Value n (unaryCost w) (asNumber w i) (i:Rat) :=
  ⟨⟨input_correct (Bits.Size.index (Nat.le_trans e h)),Bits.Size.index e⟩,Nat.le_refl _⟩

def times (w : Nat) (i : Nat) (a : Eval Fraction) :=
  let z := timesIndex w i a.out
  (⟨z.out,a.work+z.work+4⟩ : Eval _)

def timesCost (w c : Nat) := c+scaleCost w+4

theorem Value.times (u : Value k c a x) (e : i ≤ n) (h : n+k ≤ w) :
    Value (n+k) (timesCost w c) (Geometry.times w i a) ((i:Rat)*x) :=
  ⟨⟨(timesIndex_holds u.number e h).rep,(Bits.Size.index e).mul u.number.size⟩,
    Nat.add_le_add_right (Nat.add_le_add u.work (timesIndex_work ..)) _⟩

def divideBy (w : Nat) (a : Eval Fraction) (i : Nat) :=
  let t := rdiv (w+1) a.out (asNumber w i).out
  (⟨t.out,a.work+unaryCost w+t.work+6⟩ : Eval _)

def divideByCost (w c : Nat) := c+unaryCost w+(linear (w+1)+6+mulCost (w+1)+2)+6

theorem Value.divideBy (u : Value k c a x) (e : i ≤ n) (h : k+n ≤ w) :
    Value (k+n) (divideByCost w c) (Geometry.divideBy w a i) (x/(i:Rat)) := by
  have z := number_value e (show n ≤ w by omega)
  constructor
  · simp only [Geometry.divideBy]
    exact u.number.div z.number h
  simp only [Geometry.divideBy,divideByCost,rdiv,rinv_work]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right u.work _)
    (Nat.add_le_add_right (Nat.add_le_add_left (rmul_work ..) _) _)) _

end Geometry

end Orienteering.Binary
