import Orienteering.BinaryCrossingTests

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

def via (D : V → V → Eval Fraction) (w : Nat) (x y z : V) :=
  plus w (D x z) (D z y)

def better (D : V → V → Eval Fraction) (w : Nat) (x y z t : V) :=
  le w (via D w x y z) (via D w x y t)

def betterCost (w c : Nat) := cmpCost w (sumCost w c c) (sumCost w c c)

theorem Distances.via (d : Distances I k c D) (l : k+k+1 ≤ w) (x y z : V) :
    Value (k+k+1) (sumCost w c c) (Geometry.via D w x y z) (Boundary.fee I x y z) :=
  (d x z).plus (d z y) l

theorem Distances.better (d : Distances I k c D) (l : k+k+1 ≤ w) (x y z t : V) :
    Test (betterCost w c) (Geometry.better D w x y z t)
      (Boundary.fee I x y z ≤ Boundary.fee I x y t) :=
  (d.via l x y z).le (d.via l x y t) l l

def best (D : V → V → Eval Fraction) (w : Nat) (z x y : V) : List V → Eval V
  | [] => ⟨z,1⟩
  | u :: us =>
    let b := best D w z x y us
    let a := better D w x y u b.out
    ⟨if a.out then u else b.out,b.work+a.work+6⟩

def bestCost (w c n : Nat) := n*(betterCost w c+6)+1

theorem Distances.best (d : Distances I k c D) (l : k+k+1 ≤ w) (z x y : V) (xs : List V) :
    (Geometry.best D w z x y xs).out = Boundary.best I z x y xs ∧
      (Geometry.best D w z x y xs).work ≤ bestCost w c xs.length := by
  induction xs with
  | nil => exact ⟨rfl,by simp [Geometry.best,bestCost]⟩
  | cons u us ih =>
    obtain ⟨e,t⟩ := ih
    have v := d.better l x y u (Boundary.best I z x y us)
    have h := v.work
    simp only [Geometry.best,Boundary.best,e,v.truth,bestCost,List.length_cons,
      Nat.succ_mul us.length]
    unfold bestCost at t
    exact ⟨trivial,by omega⟩

end Geometry

end Orienteering.Binary
