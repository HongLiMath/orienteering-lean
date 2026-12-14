import Orienteering.BinaryMarkRings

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

def options (z : Input V) (k b j N : Nat) (u v : V) (ys : List V) (p : Fraction)
    (ok : ∃ I B, Data k z.table I B) :=
  let a := best z k b j u v ys
  let c := rings z k b N u p ok
  let xs := c.out.map (Landmark.Proposal.mk (route u v ys))
  (⟨a.out::xs,a.work+c.work+16*(j+1)*(c.out.length+1)⟩ : Eval _)

def optionsCost (k b n j N : Nat) :=
  bestCost k b n j+ringsCost k b n N+16*(j+1)*((Reserve.choices n)^N+1)

def atMarks (I : Instance V) (d : Landmark.Settings V) (u v : V) (ys : List V) (R : Rat)
    (N : Nat) :=
  Landmark.proposals I u R (Landmark.setting I d u R (route u v ys)) (route u v ys)
    (Landmark.execute I (Landmark.localize I d u R) u v ys).1 N

theorem options_spec (u v : V) (h : Ready k b z₀ I (Landmark.setting I d u R (route u v ys)))
    (s : Holds k p R) (ok : ∃ I B, Data k z₀.table I B) (len : ys.length+1 ≤ j)
    (g : (route u v ys).length ≤ k) (a : 1 ≤ k) (N : Nat) :
    let x := options z₀ k b j N u v ys p ok
    let r := atMarks I d u v ys R N
    x.out = r ∧ x.work ≤ optionsCost k b I.vertices.length j N ∧
      r.length ≤ (Reserve.choices I.vertices.length)^N+1 := by
  obtain ⟨e,t⟩ := best_spec (d:=Landmark.localize I d u R) u v h len g a
  obtain ⟨r,w,l⟩ := rings_spec h s ok u N
  simp only [options,e,r,atMarks,Landmark.proposals,List.length_cons,List.length_map]
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add t w) (Nat.mul_le_mul_left _ (Nat.succ_le_succ l)),
    Nat.succ_le_succ l⟩

end Marks

end Orienteering.Binary
