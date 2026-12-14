import Orienteering.BinaryImposePoly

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

def Checks {X : Type} (c : Nat) (r : X → Eval Bool) (f : X → Bool) :=
  ∀ v, (r v).out = f v ∧ (r v).work ≤ c

def every {X : Type} (r : X → Eval Bool) : List X → Eval Bool
  | [] => ⟨true,1⟩
  | x :: xs =>
    let v := r x
    let a := every r xs
    ⟨v.out && a.out,v.work+a.work+6⟩

def someTrue {X : Type} (r : X → Eval Bool) : List X → Eval Bool
  | [] => ⟨false,1⟩
  | x :: xs =>
    let v := r x
    let a := someTrue r xs
    ⟨v.out || a.out,v.work+a.work+6⟩

theorem Checks.every {X : Type} {r : X → Eval Bool} {f : X → Bool} {xs : List X}
    (h : Checks c r f) (l : xs.length ≤ n) :
    (Geometry.every r xs).out = xs.all f ∧
    (Geometry.every r xs).work ≤ chooseCost n c := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,by simp [Geometry.every,chooseCost]⟩
  | cons x xs ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      obtain ⟨e,t⟩ := ih (Nat.le_of_succ_le_succ l)
      obtain ⟨a,y⟩ := h x
      simp only [Geometry.every,e,a,List.all_cons,chooseCost,Nat.succ_mul n]
      unfold chooseCost at t
      exact ⟨trivial,by omega⟩

theorem Checks.someTrue {X : Type} {r : X → Eval Bool} {f : X → Bool} {xs : List X}
    (h : Checks c r f) (l : xs.length ≤ n) :
    (Geometry.someTrue r xs).out = xs.any f ∧
    (Geometry.someTrue r xs).work ≤ chooseCost n c := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,by simp [Geometry.someTrue,chooseCost]⟩
  | cons x xs ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      obtain ⟨e,t⟩ := ih (Nat.le_of_succ_le_succ l)
      obtain ⟨a,y⟩ := h x
      simp only [Geometry.someTrue,e,a,List.any_cons,chooseCost,Nat.succ_mul n]
      unfold chooseCost at t
      exact ⟨trivial,by omega⟩

end Geometry

end Orienteering.Binary
