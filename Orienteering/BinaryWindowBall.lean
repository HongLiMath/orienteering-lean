import Orienteering.BinaryGeometryRun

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

def inside (A : V → V → Eval Fraction) (w : Nat) (a : Eval Fraction) (x : V) (i : Nat) (v : V) :=
  Geometry.le w (A x v) (Geometry.times w i a)

def insideCost (w c j : Nat) := cmpCost w c (timesCost w j)

theorem inside_spec (d : Distances I k c A) (v : Value b j a g)
    (l : k ≤ w) (t : i+b ≤ w) (x : V) :
    Checks (insideCost w c j) (inside A w a x i) (Carve.inside I g x i) := by
  intro y
  have t₀ := (d x y).le (v.times (Nat.le_refl i) t) l t
  exact ⟨t₀.eq,t₀.work⟩

def ball (A : V → V → Eval Fraction) (w : Nat) (a : Eval Fraction) (x : V) (xs : List V) (i : Nat) :=
  Geometry.choose (inside A w a x i) xs

def outside (A : V → V → Eval Fraction) (w : Nat) (a : Eval Fraction) (x : V) (xs : List V) (i : Nat) :=
  Geometry.choose (fun y => let z := inside A w a x i y
                   (⟨!z.out,z.work+1⟩ : Eval _)) xs

def ballCost (w c j m : Nat) := Geometry.chooseCost m (insideCost w c j)
def outsideCost (w c j m : Nat) := Geometry.chooseCost m (insideCost w c j+1)

theorem ball_spec (d : Distances I k c A) (v : Value b j a g)
    (l : k ≤ w) (t : i+b ≤ w) (z : xs.length ≤ m) (x : V) :
    (ball A w a x xs i).out = Carve.ball I g x xs i ∧
      (ball A w a x xs i).work ≤ ballCost w c j m :=
  Geometry.choose_spec (inside_spec d v l t x) z

theorem outside_spec (d : Distances I k c A) (v : Value b j a g)
    (l : k ≤ w) (t : i+b ≤ w) (z : xs.length ≤ m) (x : V) :
    (outside A w a x xs i).out = Carve.outside I g x xs i ∧
      (outside A w a x xs i).work ≤ outsideCost w c j m := by
  apply Geometry.choose_spec _ z
  intro y
  obtain ⟨e,h⟩ := inside_spec d v l t x y
  exact ⟨congrArg (! ·) e,Nat.add_le_add_right h _⟩

end Windows

end Orienteering.Binary
