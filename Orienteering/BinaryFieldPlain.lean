import Orienteering.BinaryFieldProbe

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

def plain (T : Tables V) (k m : Nat) (orig : V) (p q a : Fraction) (u v : V) :=
  let x := kernel T k orig u v p q
  let z := probe T x.out k m orig p q a [u,v]
  (⟨z.out,x.work+z.work+8⟩ : Eval _)

def plainCost (k n m : Nat) := croppedCost k (insideCost k)+probeCost k n m+8

theorem terminal_flags (t : 2 ≤ k) (u v : V) : Forest.Flags k [u,v] (terminals u v) :=
  ⟨t,fun _ => by simp [terminals]⟩

theorem plain_spec (d : Data k T I B) (h : Holds k p R) (l : Holds k q L)
    (r : Holds k a η) (s : m ≤ k) (t : 2 ≤ k) (orig u v : V) :
    let n := I.vertices.length
    let z := plain T k m orig p q a u v
    let y := (flagsFor I orig u v R L η m).flatMap (positions I orig R)
    Paired Eq z.out y ∧ z.work ≤ plainCost k n m ∧ y.length ≤ flagBound n m*(n*n) := by
  obtain ⟨e,c⟩ := kernel_spec d h l orig u v
  obtain ⟨f,w,b⟩ := probe_spec d e h l r (terminal_flags t u v) s t
    (flags_count I orig u v R L η m) orig
  exact ⟨f,Nat.add_le_add_right (Nat.add_le_add c w) _,b⟩

def cuts (T : Tables V) (k m : Nat) (orig : V) (p q a : Fraction) :=
  many (fun u => many (plain T k m orig p q a u) T.vertices) T.vertices

def cutsCost (k n m : Nat) :=
  let x := flagBound n m*(n*n)
  manyCost n (manyCost n (plainCost k n m) x) (n*x)

theorem cuts_spec (d : Data k T I B) (h : Holds k p R) (l : Holds k q L)
    (r : Holds k a η) (s : m ≤ k) (t : 2 ≤ k) (orig : V) :
    let z := cuts T k m orig p q a
    z.out = cutPorts I orig R L η m ∧ z.work ≤ cutsCost k I.vertices.length m := by
  have e := Catalog.many_of (Nat.le_refl I.vertices.length) (fun u _ =>
    Catalog.many_of (Nat.le_refl I.vertices.length) (fun v _ =>
      plain_spec d h l r s t orig u v))
  simp only [cuts,d.vertices]
  exact ⟨Catalog.paired_eq e.1,e.2.1⟩

end Fields

end Orienteering.Binary
