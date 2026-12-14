import Orienteering.BinaryRunLoaded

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

structure Value (k c : Nat) (z : Eval Fraction) (x : Rat) : Prop where
  number : Holds k z.out x
  work : z.work ≤ c

structure Test (c : Nat) (z : Eval Bool) (P : Prop) : Prop where
  truth : z.out = true ↔ P
  work : z.work ≤ c

theorem Test.eq [Decidable P] (d : Test c z P) : z.out = decide P :=
  Bool.eq_iff_iff.mpr (d.truth.trans decide_eq_true_iff.symm)

theorem Value.mono (u : Value k c a x) (h : k ≤ n) (l : c ≤ m) :
    Value n m a x := ⟨u.number.mono h,Nat.le_trans u.work l⟩

theorem Value.bound (u : Value k c a x) (h : k ≤ n) : Value n c a x :=
  u.mono h (Nat.le_refl c)

def plus (w : Nat) (a d : Eval Fraction) :=
  let t := radd (w+1) a.out d.out
  (⟨t.out,a.work+d.work+t.work+6⟩ : Eval _)

def sub (w : Nat) (a d : Eval Fraction) :=
  let t := rsub (w+1) a.out d.out
  (⟨t.out,a.work+d.work+t.work+6⟩ : Eval _)

def sumCost (w c j : Nat) := c+j+addCost (w+1)+8

theorem Value.plus (u : Value k c a x) (v : Value b j d y) (e : k+b+1 ≤ w) :
    Value (k+b+1) (sumCost w c j) (Geometry.plus w a d) (x+y) := by
  constructor
  · simp only [Geometry.plus]
    exact Holds.add u.number v.number e
  have h := u.work
  have i := v.work
  have t := radd_work (w+1) a.out d.out
  simp only [Geometry.plus,sumCost]
  omega

theorem Value.sub (u : Value k c a x) (v : Value b j d y) (e : k+b+1 ≤ w) :
    Value (k+b+1) (sumCost w c j) (Geometry.sub w a d) (x-y) := by
  constructor
  · simp only [Geometry.sub]
    exact Holds.sub u.number v.number e
  have h := u.work
  have i := v.work
  have t := rsub_work (w+1) a.out d.out
  simp only [Geometry.sub,sumCost]
  omega

end Geometry

end Orienteering.Binary
