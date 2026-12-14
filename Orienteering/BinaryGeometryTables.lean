import Orienteering.BinaryGeometryLocalPrize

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

def entry {X : Type} (f : X → Eval Fraction) (x : X) :=
  let u := f x
  (⟨(x,u.out),u.work+4⟩ : Eval _)

def materialize (vs : List V) (D : V → V → Eval Fraction) (r : V → Eval Fraction) :=
  let a := visit (entry (fun e : V × V => D e.1 e.2)) (pairs vs)
  let b := visit (entry r) vs
  (⟨⟨vs,a.out,b.out,Binary.zero⟩,a.work+b.work+8*(vs.length+1)*(vs.length+1)⟩ :
    Eval (Tables V))

def tableCost (n c j : Nat) :=
  visitCost (n*n) (c+4)+visitCost n (j+4)+8*(n+1)*(n+1)

theorem table_work (d : Distances I k c D) (h : Positions I.w b j r)
    (e : I.vertices.length ≤ n) :
    (materialize I.vertices D r).work ≤ tableCost n c j := by
  have a : (pairs I.vertices).length ≤ n*n := by
    rw [pairs,pair_count]
    exact Nat.mul_le_mul e e
  simp only [materialize,tableCost]
  exact Nat.add_le_add (Nat.add_le_add
    (visit_work (fun x _ => Nat.add_le_add_right (d x.1 x.2).work _) a)
    (visit_work (fun x _ => Nat.add_le_add_right (h x).work _) e))
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ e)) (Nat.succ_le_succ e))

variable [DecidableEq V]

theorem table_data (d : Distances I k c D) (h : Positions I.w b j r)
    (e : I.vertices.length ≤ w) (u : k ≤ w) (t : b ≤ w) :
    Data w (materialize I.vertices D r).out I 0 := by
  refine ⟨e,⟨fun x y => (d x y).number.size.mono u,fun x => (h x).number.size.mono t⟩,
    Size.zero w,rfl,?_,?_,?_,?_,zero_rep⟩
  · simp only [materialize,visit_out,List.length_map,pairs,pair_count]
    exact Nat.mul_le_mul e e
  · simp only [materialize,visit_out,List.length_map,e]
  · intro x y
    have a : (x,y) ∈ pairs I.vertices :=
      List.mem_flatMap.mpr ⟨x,I.complete x,List.mem_map.mpr ⟨y,I.complete y,rfl⟩⟩
    simp only [materialize,visit_out,entry,lookup_map _ _ a]
    exact (d x y).number.rep
  · intro x
    simp only [materialize,visit_out,entry,lookup_map _ _ (I.complete x)]
    exact (h x).number.rep
end Geometry

end Orienteering.Binary
