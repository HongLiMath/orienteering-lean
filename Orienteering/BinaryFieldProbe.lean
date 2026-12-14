import Orienteering.BinaryFieldFronts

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

/-- The two searches use different local instances, but their second
job and the conversion of components to states coincide. -/
def probe (T U : Tables V) (k m : Nat) (orig : V) (p q a : Fraction) (flags : List V) :=
  let js := [Forest.pack U flags, Forest.pack T []]
  let f := Catalog.catalog U k flags js q a m
  let z := many (all T k orig p) f.out
  (⟨z.out,f.work+z.work+12⟩ : Eval _)

def probeCost (k n m : Nat) :=
  Catalog.catalogCost k+frontsCost k n (flagBound n m)+12

def masks (I J : Instance V) (A : V → Bool) (L η : Rat) (m : Nat) :=
  Cuts.catalog J A [Param.job J A, Param.job I (fun _ => false)] L η m

theorem probe_spec (d : Data k T I B) (e : Data k U J 0) (h : Holds k p R)
    (l : Holds k q L) (r : Holds k a η) (f : Forest.Flags k flags A)
    (s : m ≤ k) (t : 2 ≤ k)
    (b : (masks I J A L η m).length ≤ flagBound I.vertices.length m) (orig : V) :
    let n := I.vertices.length
    let z := probe T U k m orig p q a flags
    let y := (masks I J A L η m).flatMap (positions I orig R)
    Paired Eq z.out y ∧ z.work ≤ probeCost k n m ∧ y.length ≤ flagBound n m*(n*n) := by
  have empty : Forest.Flags k ([] : List V) (fun _=>false) :=
    ⟨Nat.zero_le _, fun _ => by simp⟩
  have js : Forest.HasJobs k [Forest.pack U flags, Forest.pack T []]
      [Param.job J A, Param.job I (fun _ => false)] := .cons (.make e f) (.cons (.make d empty) .nil)
  obtain ⟨x,c⟩ := Catalog.catalog_spec e f js l r s t
  obtain ⟨u,w,v⟩ := fronts_spec d h x b orig
  exact ⟨u,Nat.add_le_add_right (Nat.add_le_add c w) _,v⟩

end Fields

end Orienteering.Binary
