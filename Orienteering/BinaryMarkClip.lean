import Orienteering.BinaryMarkCut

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
variable {ts us vs : List (Trip V)} {log : List (Landmark.Entry V)}
    {fs : List (Frame V)} {f : Landmark.Proposal V} {ans : Landmark.Result V}

def clip (T : Tables V) (k b n j h : Nat) (ss : List (Charge V)) (p : Fraction)
    (f : Landmark.Proposal V) (all : Bool) :=
  let r := Geometry.choose (clearTest k f.anchors) ss
  let z := cut T k b n (4*h) j r.out p all (arcs f.trips).length f.trips
  (⟨z.out,r.work+z.work+16*(h+1)⟩ : Eval _)

def clipCost (k b n j h : Nat) :=
  Geometry.chooseCost n (Geometry.chooseCost k (findCost k)+2)+
    (h*cutCost k b n (4*h) j+1)+16*(h+1)

theorem clip_spec (a : Data k T I B) (s : Holds j p L)
    (d : Paired (Flow.Matches k b) ss (increments fs)) (c : (increments fs).length ≤ n)
    (g : f.anchors.length ≤ k) (t : Landmark.units f ≤ h) (all : Bool) :
    let r := clip T k b n j h ss p f all
    r.out = (Evaluation.clip I fs f L h 0 all).out ∧ r.work ≤ clipCost k b n j h := by
  obtain ⟨y,v⟩ := clear_spec d c g
  have l : (Landmark.clear f.anchors (increments fs)).length ≤ n :=
    Nat.le_trans (List.length_filter_le ..) c
  unfold Landmark.units at t
  have m : Evaluation.bulk f.trips+3*(arcs f.trips).length ≤ 4*h := by
    unfold Evaluation.bulk;omega
  have z : (arcs f.trips).length ≤ h := by omega
  obtain ⟨e,w⟩ := cut_spec a s y l all m
  have u := Nat.le_trans w (Nat.add_le_add_right (Nat.mul_le_mul_right _ z) 1)
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add v u) _⟩
  cases all <;> simp only [clip,e,Evaluation.clip,Evaluation.cut_one,Evaluation.cut_all]

theorem short_spec (a : Data k T I B) (s : Holds j p L)
    (u : Paired (Flow.Matches k b) ss (increments (d.frames I)))
    (c : (increments (d.frames I)).length ≤ n) (g : f.anchors.length ≤ k)
    (t : Landmark.units f ≤ h) :
    let r := clip T k b n j h ss p f false
    r.out = Landmark.short I d L f ∧ r.work ≤ clipCost k b n j h ∧
      Evaluation.bulk (Landmark.short I d L f) ≤ 4*h := by
  obtain ⟨y,v⟩ := clip_spec a s u c g t false
  simp only [Evaluation.clip,Evaluation.cut_one] at y
  exact ⟨y,v,Nat.le_trans (Landmark.short_count ..) (Nat.mul_le_mul_left _ t)⟩

end Marks

end Orienteering.Binary
