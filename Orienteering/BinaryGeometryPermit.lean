import Orienteering.BinaryGeometryStateTable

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

def pass (w : Nat) (r : V → Eval Fraction) (a : Eval Fraction) (xs : List V) (e : V × V) :=
  every (fun z => allowed w r a z e) xs

def permit (vs : List V) (w : Nat) (r : V → Eval Fraction) (a : Eval Fraction) (xs : List V) :=
  let s := choose (pass w r a xs) (pairs vs)
  (⟨s.out,s.work+8*(vs.length+1)*(vs.length+1)⟩ : Eval _)

def permitCost (w c j m n : Nat) :=
  chooseCost (n*n) (chooseCost m (allowedCost w c j))+8*(n+1)*(n+1)

theorem Positions.pass (p : Positions f k c r) (v : Value k j a β)
    (l : bandWidth k ≤ w) (z : xs.length ≤ m) :
    Checks (chooseCost m (allowedCost w c j)) (Geometry.pass w r a xs) (Boundary.legal f xs β) := by
  intro e
  have h : Checks (allowedCost w c j) (fun x => Geometry.allowed w r a x e)
      (fun x=>Boundary.allowed f x β e) := fun x=>p.allowed v l x e
  exact h.every z

theorem Positions.permit (p : Positions f k c r) (v : Value k j a β)
    (l : bandWidth k ≤ w) (z : xs.length ≤ m) (s : ys.length ≤ n) :
    (Geometry.permit ys w r a xs).out = Queries.edgeList ys (Boundary.legal f xs β) ∧
      (Geometry.permit ys w r a xs).work ≤ permitCost w c j m n := by
  have b : (pairs ys).length ≤ n*n := by
    rw [pairs,pair_count]
    exact Nat.mul_le_mul s s
  obtain ⟨e,t⟩ := choose_spec (p.pass v l z) b
  exact ⟨e,Nat.add_le_add t
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.succ_le_succ s)) (Nat.succ_le_succ s))⟩
end Geometry

end Orienteering.Binary
