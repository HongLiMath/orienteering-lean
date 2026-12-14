import Orienteering.BinaryMarkSlice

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

def chop (T : Tables V) (k m w : Nat) (p : Fraction) :
    List (Trip V) → Eval (Landmark.Result V)
  | [] => ⟨([],[]),1⟩
  | t::ts =>
    let d := travel T k m t.arcs
    let a := Geometry.le w ⟨p,0⟩ d
    if a.out then
      let r := slice T k (w+m*(k+1)) p t.src t.arcs
      ⟨Landmark.snip t ts r.out,a.work+r.work+12*(m+1)⟩
    else
      let b := Geometry.sub w ⟨p,0⟩ d
      let z := chop T k m w b.out ts
      ⟨(t::z.out.1,z.out.2),a.work+b.work+z.work+6⟩

def tripCost (k m w : Nat) :=
  cmpCost w 0 (travelCost k m)+Geometry.sumCost w 0 (travelCost k m)+
    (m*edgeCost k (w+m*(k+1))+1)+12*(m+1)+6

theorem chop_spec (h : Data k T I B) (s : Holds b p L) (l : (arcs ts).length ≤ m)
    (room : b+ts.length*((k+1)*m+1) ≤ w) :
    let z := chop T k m w p ts
    z.out = Landmark.chop I L ts ∧ z.work ≤ ts.length*tripCost k m w+1 := by
  induction ts generalizing p b L with
  | nil => simp [chop,Landmark.chop]
  | cons t ts ih =>
    rw [List.length_cons,Nat.succ_mul] at room
    rw [arcs,List.flatMap_cons,List.length_append] at l
    have len : t.arcs.length ≤ m := by omega
    have r := travel_spec h len
    have a := (Lanes.base s).le r (show b ≤ w by omega) (by omega)
    have f := (Lanes.base s).sub r (show b+(k+1)*m+1 ≤ w by omega)
    obtain ⟨z,g⟩ := ih f.number (by unfold arcs;omega) (by omega)
    obtain ⟨e,c⟩ := slice_spec h s (Nat.add_le_add (show b ≤ w by omega)
      (Nat.mul_le_mul_right (k+1) len)) t.src
    have x := Nat.le_trans c (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)
    have y := a.work
    have j := f.work
    simp only [chop,Landmark.chop,a.eq,decide_eq_true_eq,List.length_cons,Nat.succ_mul,z,e]
    split
    · exact ⟨rfl,by dsimp only; unfold tripCost; omega⟩
    exact ⟨rfl,by dsimp only; unfold tripCost at *;omega⟩

end Marks

end Orienteering.Binary
