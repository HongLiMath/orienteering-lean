import Orienteering.BinaryFieldTables

namespace Orienteering.Binary

namespace Fields
open Bits Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search (Evaluation.Request)
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L x y : Rat} {p q a : Fraction}
    {xs ys zs lo hi flags : List V} {A φ : V → Bool} {orig u v z : V}
    {test : V → Eval Bool} {rs : List Fraction} {prices : List Rat} 
    {us : List (List V)} {fs : List (V → Bool)}

def cropped (T : Tables V) (k : Nat) (u : V) (q : Fraction) (test : V → Eval Bool) :=
  let b := project T k u (within T k u q)
  let z := adjust b.out k test
  (⟨z.out,b.work+z.work+8⟩ : Eval _)

def croppedCost (k c : Nat) := projectCost k (withinCost k)+adjustCost k c+8

theorem cropped_spec (d : Data k T I B) (h : Holds k q L) (u : V) (s : Checks c test A) :
    Data k (cropped T k u q test).out (Cuts.muted (inBall I u L) A) 0 ∧
      (cropped T k u q test).work ≤ croppedCost k c := by
  obtain ⟨a,b⟩ := project_spec d (within_spec d h u) u
  obtain ⟨e,f⟩ := adjust_spec a s
  exact ⟨e,Nat.add_le_add_right (Nat.add_le_add b f) _⟩

def kernel (T : Tables V) (k : Nat) (orig u v : V) (p q : Fraction) :=
  cropped T k u q (inside T k orig u v p)

theorem kernel_spec (d : Data k T I B) (s : Holds k p R) (h : Holds k q L) (orig u v : V) :
    Data k (kernel T k orig u v p q).out (core I orig u v R L) 0 ∧
      (kernel T k orig u v p q).work ≤ croppedCost k (insideCost k) :=
  cropped_spec d h u (inside_spec d s orig u v)

def localField (T : Tables V) (k : Nat) (orig u v : V) (p q : Fraction) (lo hi : List V) :=
  cropped T k u q (available T k orig u v p lo hi)

theorem field_spec (d : Data k T I B) (s : Holds k p R) (h : Holds k q L) (orig u v : V)
    (l : lo.length ≤ k) (r : hi.length ≤ k) :
    Data k (localField T k orig u v p q lo hi).out (field I orig u v R L lo hi) 0 ∧
      (localField T k orig u v p q lo hi).work ≤ croppedCost k (availableCost k) :=
  cropped_spec d h u (available_spec d s orig u v l r)

end Fields

end Orienteering.Binary
