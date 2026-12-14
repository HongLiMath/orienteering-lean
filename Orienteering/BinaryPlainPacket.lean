import Orienteering.BinaryPlainSteps

namespace Orienteering.Binary

namespace Plain
open Bits Growth
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Param
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g : Rat} {p q a : Fraction}
    {xs ys zs lo hi flags : List V} {A : V → Bool} {orig u v z : V}
    {π : Fraction × Fraction} {θ : Rat × Rat} {zs₀ : List (Fraction × Fraction)}
    {js : List Forest.InputJob} {ps : List Param.Job}

structure Packet (V : Type) where
  table : Tables V
  x : V
  y : V
  i : Nat
  j : Nat
  accepted : List V

def Packet.restore (z : Packet V) : V → Option V := back z.x (fun u=>decide (u ∈ z.accepted))

structure Valid (k : Nat) (z : Packet V) (r : Evaluation.Plain V) : Prop where
  table : Data k z.table r.data 0
  x : z.x = r.x
  y : z.y = r.y
  i : z.i = r.i
  j : z.j = r.j
  count : z.accepted.length ≤ k
  restore : z.restore = r.restore

def item (T : Tables V) (k : Nat) (L : DP.Labels V) (orig : V) (p q : Fraction)
    (n i j : Nat) (v : V) :=
  let u := L.vertex i
  let a := Fields.localField T k orig u v p q (L.past i) (L.past j)
  let b := Geometry.choose (Fields.within T k u q) T.vertices
  (⟨Packet.mk a.out u v i j b.out,a.work+b.work+64*(n+k+1)⟩ : Eval _)

def itemCost (k n : Nat) :=
  Fields.croppedCost k (Fields.availableCost k)+Geometry.chooseCost k (Fields.withinCost k)+64*(n+k+1)

theorem item_spec (d : Data k T I B) (h : Holds k p R) (l : Holds k q L)
    (lab : DP.Labels V) (b : ∀ i, (lab.past i).length ≤ k) (orig v : V) (n i j : Nat) :
    let r := (Evaluation.makePlain I lab orig R L n i j v).out
    let z := item T k lab orig p q n i j v
    Valid k z.out r ∧ z.work ≤ itemCost k n := by
  obtain ⟨a,w⟩ := Fields.field_spec d h l orig (lab.vertex i) v (b i) (b j)
  obtain ⟨e,t⟩ := Geometry.choose_spec (Fields.within_spec d l (lab.vertex i)) d.size
  simp only [item,d.vertices,e,Evaluation.makePlain,Evaluation.copy_eq]
  refine ⟨⟨a,rfl,rfl,rfl,rfl,Nat.le_trans (List.length_filter_le ..) d.size,?_⟩,
    Nat.add_le_add_right (Nat.add_le_add w t) _⟩
  have f := Forest.flags_list d.size (ball I (lab.vertex i) L)
  simp only [Packet.restore,Flow.flag_bit f]

end Plain

end Orienteering.Binary
