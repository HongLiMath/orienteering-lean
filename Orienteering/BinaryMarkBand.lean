import Orienteering.BinaryPlainFromRadius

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

def inside (T : Tables V) (k : Nat) (u : V) (p : Fraction) (v : V) :=
  Geometry.le (250+k) (Geometry.read T k u v) (Geometry.times (250+k) 250 ⟨p,0⟩)

def close (T : Tables V) (k : Nat) (p : Fraction) (e : V × V) :=
  Geometry.lt (250+k) (Geometry.read T k e.1 e.2) (Geometry.times (250+k) 200 ⟨p,0⟩)

def bandCost (k : Nat) := cmpCost (250+k) (readCost k) (timesCost (250+k) 0)

theorem inside_spec (h : Data k T I B) (s : Holds k p R) (u : V) :
    Checks (bandCost k) (inside T k u p) (Landmark.ball I u (250*R)) := by
  intro v
  have f := (Lanes.base s).times (Nat.le_refl 250) (Nat.le_refl (250+k))
  have z := (read_spec h u v).le f (Nat.le_add_left ..) (Nat.le_refl (250+k))
  exact ⟨z.eq,z.work⟩

theorem close_spec (h : Data k T I B) (s : Holds k p R) :
    Checks (bandCost k) (close T k p)
      (fun e => decide (I.d e.1 e.2 < 200*R)) := by
  intro e
  have c : 200+k ≤ 250+k := by omega
  have f := (Lanes.base s).times (Nat.le_refl 200) c
  have z := (read_spec h e.1 e.2).lt f (Nat.le_add_left ..) c
  exact ⟨z.eq,z.work⟩

def free (k : Nat) (pins : List V) (H : List (V × V)) (z : V) :=
  let a := inList k pins z
  let b := Geometry.someTrue (fun e : V × V => ⟨decide (z=e.1 ∨ z=e.2),6⟩) H
  (⟨(!a.out) && (!b.out),a.work+b.work+4⟩ : Eval _)

def freeCost (k m : Nat) := findCost k+Geometry.chooseCost m 6+4

theorem free_spec (f : pins.length ≤ k) (s : H.length ≤ m) :
    Checks (freeCost k m) (free k pins H)
      (fun z => (!decide (z ∈ pins)) && (!Landmark.visited H z)) := by
  intro z
  have r : Checks 6 (fun e : V × V => ⟨decide (z=e.1 ∨ z=e.2),6⟩)
      (fun e => decide (z=e.1 ∨ z=e.2)) := fun _ => ⟨rfl,Nat.le_refl _⟩
  obtain ⟨y,t⟩ := r.someTrue s
  simp only [free,y,Landmark.visited,inList_eq]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add (inList_work z f) t) _⟩

end Marks

end Orienteering.Binary
