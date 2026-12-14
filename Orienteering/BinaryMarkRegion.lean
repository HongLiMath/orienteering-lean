import Orienteering.BinaryMarkBand

namespace Orienteering.Binary

namespace Marks
open Bits Growth Geometry Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g lam : Rat} {p q a : Fraction}
    {xs ys zs pins flags : List V} {A : V → Bool} {orig u v z : V}
    {H K es qs : List (V × V)} {e : V × V} {Z : Zone V} {d : Landmark.Settings V}

def area (I : Instance V) (u : V) (R : Rat) (pins : List V) :=
  let z := Landmark.band I u R
  {z with vet := fun y => z.vet y && !decide (y ∈ pins)}

def region (T : Tables V) (k : Nat) (u : V) (p : Fraction)
    (pins : List V) (H : List (V × V)) :=
  let x := Geometry.choose (inside T k u p) T.vertices
  let y := Geometry.choose (free k pins H) T.vertices
  let a := Geometry.choose (close T k p) (pairs T.vertices)
  let n := T.vertices.length
  (⟨Flow.ZoneTable.mk x.out y.out a.out,x.work+y.work+a.work+8*(n+1)*(n+1)⟩ : Eval _)

def regionCost (k m : Nat) :=
  Geometry.chooseCost k (bandCost k)+Geometry.chooseCost k (freeCost k m)+
    Geometry.chooseCost (k*k) (bandCost k)+8*(k+1)*(k+1)

theorem region_spec (h : Data k T I B) (s : Holds k p R) (u : V)
    (f : pins.length ≤ k) (t : H.length ≤ m) :
    let z := region T k u p pins H
    Flow.RegionData k z.out (Landmark.reduce (area I u R pins) H) ∧
      z.work ≤ regionCost k m := by
  have l : (pairs I.vertices).length ≤ k*k := by
    rw [pairs,pair_count]
    exact Nat.mul_le_mul h.size h.size
  obtain ⟨a,c⟩ := Geometry.choose_spec (inside_spec h s u) h.size
  obtain ⟨b,d⟩ := Geometry.choose_spec (free_spec f t) h.size
  obtain ⟨e,w⟩ := Geometry.choose_spec (close_spec h s) l
  simp only [region,h.vertices,a,b,e]
  refine ⟨⟨Forest.flags_list h.size _,?_,?_⟩,Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add c d) w)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.succ_le_succ h.size)) (Nat.succ_le_succ h.size))⟩
  · simp only [Landmark.reduce,area,Landmark.band,Bool.true_and]
    exact Forest.flags_list h.size _
  exact Queries.scan_edges h.size (fun x => decide (I.d x.1 x.2 < 200*R))

end Marks

end Orienteering.Binary
