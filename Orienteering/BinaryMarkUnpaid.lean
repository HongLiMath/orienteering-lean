import Orienteering.BinaryMarkClipPoly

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

def nextTest (k : Nat) (xs : List V) (H : List (V × V)) (s : Charge V) :=
  let a := Geometry.someTrue (incident k s) H
  let b := clearTest k xs s
  (⟨!(a.out && b.out),a.work+b.work+4⟩ : Eval _)

def unpaid (k : Nat) (ss : List (Charge V)) (xs : List V) (H : List (V × V)) (ys : List V) :=
  let a := Geometry.choose (clearTest k ys) ss
  let r := Geometry.choose (nextTest k xs H) a.out
  (⟨r.out,a.work+r.work+6⟩ : Eval _)

def unpaidCost (k n m : Nat) :=
  let c := Geometry.chooseCost k (findCost k)+2
  Geometry.chooseCost n c+Geometry.chooseCost n (Geometry.chooseCost m (incidentCost k)+c+4)+6

theorem unpaid_spec (d : Paired (Flow.Matches k b) ss (increments fs))
    (c : (increments fs).length ≤ n) (x : xs.length ≤ k) (y : ys.length ≤ k) (t : H.length ≤ m) :
    let r := unpaid k ss xs H ys
    let bs := Landmark.unpaid fs xs H ys
    Paired (Flow.Matches k b) r.out bs ∧ r.work ≤ unpaidCost k n m ∧ bs.length ≤ n := by
  obtain ⟨u,w⟩ := clear_spec d c y
  have l : (Landmark.clear ys (increments fs)).length ≤ n :=
    Nat.le_trans (List.length_filter_le ..) c
  have test (a : Charge V) (z : Discount.Block V) (h : Flow.Matches k b a z) :
      (nextTest k xs H a).out = (!(Discount.touches z H && !Batch.pin xs z)) ∧
      (nextTest k xs H a).work ≤ Geometry.chooseCost m (incidentCost k)+
        (Geometry.chooseCost k (findCost k)+2)+4 := by
    have e : Checks (findCost k) (inList k a.members) z.mask :=
      fun v => ⟨by rw [inList_eq,Flow.flag_bit h.mask],inList_work v h.mask.len⟩
    obtain ⟨r,g⟩ := e.someTrue x
    obtain ⟨v,f⟩ := (incident_spec h).someTrue t
    simp only [nextTest,Discount.touches,clearTest,r,v,Batch.pin]
    exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add f (Nat.add_le_add_right g _)) _⟩
  obtain ⟨p,z⟩ := choose_paired u l test
  exact ⟨p,Nat.add_le_add_right (Nat.add_le_add w z) _,Nat.le_trans (List.length_filter_le ..) l⟩

end Marks

end Orienteering.Binary
