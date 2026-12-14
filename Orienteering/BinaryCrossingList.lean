import Orienteering.BinaryBestCrossing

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

def choose {X : Type} (r : X → Eval Bool) : List X → Eval (List X)
  | [] => ⟨[],1⟩
  | x :: xs =>
    let a := r x
    let d := choose r xs
    ⟨if a.out then x :: d.out else d.out,a.work+d.work+6⟩

def chooseCost (n c : Nat) := n*(c+6)+1

theorem choose_spec {X : Type} {r : X → Eval Bool} {f : X → Bool} {ys : List X}
    (p : ∀ x, (r x).out = f x ∧ (r x).work ≤ c) (l : ys.length ≤ n) :
    (choose r ys).out = ys.filter f ∧ (choose r ys).work ≤ chooseCost n c := by
  induction ys generalizing n with
  | nil => exact ⟨rfl,by simp [choose,chooseCost]⟩
  | cons x xs ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      obtain ⟨e,t⟩ := ih (Nat.le_of_succ_le_succ l)
      obtain ⟨a,y⟩ := p x
      simp only [choose,e,a,List.filter_cons,chooseCost,Nat.succ_mul n]
      unfold chooseCost at t
      exact ⟨trivial,by omega⟩

def gate (D : V → V → Eval Fraction) (w : Nat) (r : V → Eval Fraction)
    (a : Eval Fraction) (vs : List V) (z x y : V) :=
  let t := choose (near w r a z) vs
  let d := best D w z x y t.out
  (⟨d.out,t.work+d.work+4⟩ : Eval _)

def gateCost (w c j t n : Nat) := chooseCost n (nearCost w j t)+bestCost w c n+4

theorem Distances.gate (d : Distances I k c D) (p : Positions f b j r) (u : Value b t a β)
    (l : k+k+1 ≤ w) (h : bandWidth b ≤ w) (s : I.vertices.length ≤ n) (z x y : V) :
    (Geometry.gate D w r a I.vertices z x y).out = Boundary.gate I f z β x y ∧
    (Geometry.gate D w r a I.vertices z x y).work ≤ gateCost w c j t n := by
  obtain ⟨e,v⟩ := choose_spec (p.near u h z) s
  obtain ⟨eq,g⟩ := d.best l z x y (I.vertices.filter (Boundary.close f z β))
  have size : (I.vertices.filter (Boundary.close f z β)).length ≤ n :=
    Nat.le_trans (List.length_filter_le ..) s
  simp only [Geometry.gate,e]
  exact ⟨eq,Nat.add_le_add_right (Nat.add_le_add v
    (Nat.le_trans g (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) _))) _⟩

end Geometry

end Orienteering.Binary
