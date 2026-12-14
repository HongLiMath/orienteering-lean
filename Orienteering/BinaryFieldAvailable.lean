import Orienteering.BinaryFieldCore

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

def available (T : Tables V) (k : Nat) (orig u v : V) (p : Fraction) (lo hi : List V) (z : V) :=
  let x := inside T k orig u v p z
  let y := nearby T k u v p z
  let l := inList k lo z
  let r := inList k hi z
  (⟨x.out || (!l.out && r.out && y.out),x.work+y.work+l.work+r.work+8⟩ : Eval _)

def availableCost (k : Nat) := insideCost k+nearbyCost k+findCost k+findCost k+8

theorem available_spec (d : Data k T I B) (h : Holds k p R) (orig u v : V)
    (s : lo.length ≤ k) (t : hi.length ≤ k) :
    Checks (availableCost k) (available T k orig u v p lo hi)
      (Cuts.available I orig u v R lo hi) := by
  intro z
  obtain ⟨e,f⟩ := inside_spec d h orig u v z
  obtain ⟨g,r⟩ := nearby_spec d h u v z
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [available,Cuts.available,e,g,inList_eq,and_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add f r) (inList_work z s)) (inList_work z t)) _

def within (T : Tables V) (k : Nat) (u : V) (q : Fraction) (z : V) :=
  Geometry.le k (Geometry.read T k u z) ⟨q,0⟩

def withinCost (k : Nat) := cmpCost k (readCost k) 0

theorem within_spec (d : Data k T I B) (q₀ : Holds k q L) (u : V) :
    Checks (withinCost k) (within T k u q) (ball I u L) := by
  intro z
  have v := (read_spec d u z).le (Lanes.base q₀) (Nat.le_refl k) (Nat.le_refl k)
  exact ⟨v.eq,v.work⟩

end Fields

end Orienteering.Binary
