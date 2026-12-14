import Orienteering.BinaryLaneProposals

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

def testWidth (k : Nat) := (k+k+1)+(104+k)+1

def inside (T : Tables V) (k : Nat) (orig u v : V) (p : Fraction) (z : V) :=
  let w := testWidth k
  let r := Geometry.read T k orig
  let x := Geometry.times w 6 ⟨p,0⟩
  let l := Geometry.lt w (Geometry.plus w (r u) x) (r z)
  let h := Geometry.lt w (r z) (Geometry.sub w (r v) x)
  (⟨decide (z = u ∨ z = v) || (l.out && h.out),l.work+h.work+12⟩ : Eval _)

def insideCost (k : Nat) :=
  let w := testWidth k
  let c := readCost k
  let j := sumCost w c (timesCost w 0)
  cmpCost w j c+cmpCost w c j+12

theorem inside_spec (d : Data k T I B) (h : Holds k p R) (orig u v : V) :
    Checks (insideCost k) (inside T k orig u v p) (Cuts.middle I orig u v R) := by
  intro z
  let w := testWidth k
  have t : k+(6+k)+1 ≤ w := by unfold w testWidth;omega
  have s : k ≤ w := by omega
  have r := read_spec d orig
  have a := (Lanes.base h).times (Nat.le_refl 6) (show 6+k ≤ w by omega)
  have l := ((r u).plus a t).lt (r z) t s
  have b := (r z).lt ((r v).sub a t) s t
  constructor
  · apply Bool.eq_iff_iff.mpr
    unfold w at l b
    simp only [inside,Cuts.middle,Bool.or_eq_true,Bool.and_eq_true,l.truth,b.truth,
      decide_eq_true_eq,or_assoc]
    rfl
  exact Nat.add_le_add_right (Nat.add_le_add l.work b.work) _

def nearby (T : Tables V) (k : Nat) (u v : V) (p : Fraction) (z : V) :=
  let w := testWidth k
  let a := Geometry.times w 50 ⟨p,0⟩
  let l := Geometry.le w (Geometry.read T k u z) a
  let r := Geometry.le w (Geometry.read T k v z) a
  (⟨l.out || r.out,l.work+r.work+4⟩ : Eval _)

def nearbyCost (k : Nat) :=
  let w := testWidth k
  let c := cmpCost w (readCost k) (timesCost w 0)
  c+c+4

theorem nearby_spec (d : Data k T I B) (h : Holds k p R) (u v : V) :
    Checks (nearbyCost k) (nearby T k u v p)
      (fun z => decide (I.d u z ≤ 50*R ∨ I.d v z ≤ 50*R)) := by
  intro z
  let w := testWidth k
  have t : 50+k ≤ w := by unfold w testWidth;omega
  have s : k ≤ w := by omega
  have a := (Lanes.base h).times (Nat.le_refl 50) t
  have l := (read_spec d u z).le a s t
  have b := (read_spec d v z).le a s t
  constructor
  · apply Bool.eq_iff_iff.mpr
    unfold w at l b
    simp only [nearby,Bool.or_eq_true,l.truth,b.truth,decide_eq_true_eq]
    rfl
  exact Nat.add_le_add_right (Nat.add_le_add l.work b.work) _

end Fields

end Orienteering.Binary
