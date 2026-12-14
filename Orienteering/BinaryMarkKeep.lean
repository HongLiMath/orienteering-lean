import Orienteering.BinaryMarkExclude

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
open Flow (Charge Matches)
variable {z₀ : Input V} {bs : List (Discount.Block V)} {ss : List (Charge V)}
    {r : Charge V} {s : Discount.Block V} {ps : List (V × V)}

def billWidth (k b n : Nat) := (k+1)*k+(2+b+1)*n+1

def bill (T : Tables V) (k b n : Nat) (ss : List (Charge V)) (H K : List (V × V)) :=
  let y := exclude k ss H
  let z := Geometry.sub (billWidth k b n) (travel T k k K) (saved k b n y.out K)
  (⟨z.out,y.work+z.work+6⟩ : Eval _)

def billCost (k b n m : Nat) :=
  excludeCost k n m+Geometry.sumCost (billWidth k b n) (travelCost k k) (savedCost k b n k)+6

theorem bill_spec (h : Data k T I B) (u : Paired (Flow.Matches k b) ss bs)
    (f : bs.length ≤ n) (l : H.length ≤ m) (t : K.length ≤ k) :
    Value (billWidth k b n) (billCost k b n m) (bill T k b n ss H K) (Landmark.bill I bs H K) := by
  obtain ⟨a,c⟩ := exclude_spec u f l
  have j : (Landmark.available bs H).length ≤ n := Nat.le_trans (List.length_filter_le ..) f
  have w : (k+1)*k+(2+b+1)*n+1 ≤ billWidth k b n := Nat.le_refl _
  have r := (travel_spec h t).sub (saved_spec a j t) w
  dsimp only [bill,billCost,Landmark.bill]
  exact ⟨r.number,Nat.add_le_add_right (Nat.add_le_add c r.work) _⟩

def keepWidth (k b n : Nat) := 6+billWidth k b n+k

def keep (T : Tables V) (k b n : Nat) (ss : List (Charge V)) (cheap : Bool)
    (H : List (V × V)) (e : V × V) (K : List (V × V)) :=
  let w := keepWidth k b n
  let x := Geometry.times w 6 (bill T k b n ss H K)
  let y := Geometry.le w x (Geometry.read T k e.1 e.2)
  (⟨!cheap || y.out,y.work+4⟩ : Eval _)

def keepCost (k b n m : Nat) :=
  let w := keepWidth k b n
  cmpCost w (timesCost w (billCost k b n m)) (readCost k)+4

theorem keep_spec (h : Data k T I B) (u : Paired (Flow.Matches k b) ss (d.blocks I))
    (f : (d.blocks I).length ≤ n) (l : H.length ≤ m) (t : K.length ≤ k)
    (cheap : Bool) (e : V × V) :
    (keep T k b n ss cheap H e K).out = Landmark.keep I d cheap H e K ∧
      (keep T k b n ss cheap H e K).work ≤ keepCost k b n m := by
  have w : 6+billWidth k b n ≤ keepWidth k b n := Nat.le_add_right ..
  have a := (bill_spec h u f l t).times (Nat.le_refl 6) w
  have p := a.le (read_spec h e.1 e.2) w (Nat.le_add_left ..)
  simp only [keep,Landmark.keep,p.eq]
  exact ⟨rfl,Nat.add_le_add_right p.work _⟩

end Marks

end Orienteering.Binary
