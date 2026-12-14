import Orienteering.BinaryWindowCrowd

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

def pick (A : V → V → Eval Fraction) (w : Nat) (a : Eval Fraction)
    (x : V) (xs : List V) (D H : Nat) :=
  let n := Carve.layers D H
  let r := search (crowd A w a x xs D) (List.range n)
  (⟨r.out.getD 0,r.work+8*(n+1)⟩ : Eval _)

def pickCost (w c j m h l : Nat) :=
  Geometry.chooseCost l (crowdCost w c j m h)+8*(l+1)

theorem pick_spec (d : Distances I k c A) (v : Value b j a g) (l : k ≤ w)
    (t : Carve.layers D H+1+b ≤ w) (z : xs.length ≤ m) (x : V) :
    (pick A w a x xs D H).out = Carve.pick I g x xs D H ∧
      (pick A w a x xs D H).work ≤ pickCost w c j m D (Carve.layers D H) := by
  have e := search_spec (test:=crowd A w a x xs D) (r:=Carve.crowd I g x xs D)
    (us:=List.range (Carve.layers D H)) (c:=crowdCost w c j m D) (fun i h =>
      crowd_spec d v l (by have := List.mem_range.mp h; omega) z x D)
  rw [List.length_range] at e
  exact ⟨congrArg (fun u : Option Nat => u.getD 0) e.1,Nat.add_le_add_right e.2 _⟩

theorem picked (I : Instance V) (g : Rat) (x : V) (xs : List V) (D H : Nat) :
    Carve.pick I g x xs D H ≤ Carve.layers D H := by
  unfold Carve.pick
  cases eq : (List.range (Carve.layers D H)).find? (Carve.crowd I g x xs D) with
  | none => exact Nat.zero_le _
  | some i => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some eq))

end Windows

end Orienteering.Binary
