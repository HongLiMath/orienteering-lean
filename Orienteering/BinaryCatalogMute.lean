import Orienteering.BinaryCatalogSearch

namespace Orienteering.Binary

namespace Catalog
open Bits Growth Geometry
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B g β η ρ x y r L : Rat} {p q a : Fraction}
    {xs ys zs flags vs : List V} {A φ : V → Bool} {orig u v z : V}
    {js : List Forest.InputJob} {ps : List Param.Job} {par : Parameters}
    {rs : List Fraction} {prices : List Rat} {us : List (List V)} {fs : List (V → Bool)}
    {guess : Guess V}

def farFrom (T : Tables V) (k : Nat) (u v : V) (a : Fraction) (x : V) :=
  let l := Geometry.lt k ⟨a,0⟩ (Geometry.read T k u x)
  let r := Geometry.lt k ⟨a,0⟩ (Geometry.read T k v x)
  (⟨l.out && r.out,l.work+r.work+4⟩ : Eval _)

def farCost (k : Nat) := cmpCost k 0 (readCost k)+cmpCost k 0 (readCost k)+4

theorem far_spec (d : Data k T I B) (h : Holds k a ρ) (u v : V) :
    Checks (farCost k) (farFrom T k u v a) (far I u v ρ) := by
  intro z
  have s : Value k 0 ⟨a,0⟩ ρ := ⟨h,Nat.le_refl _⟩
  have t := s.lt (read_spec d u z) (Nat.le_refl k) (Nat.le_refl k)
  have r := s.lt (read_spec d v z) (Nat.le_refl k) (Nat.le_refl k)
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [farFrom,far,Bool.and_eq_true,t.truth,r.truth,decide_eq_true_eq]
  exact Nat.add_le_add_right (Nat.add_le_add t.work r.work) _

def mute (T : Tables V) (k : Nat) (u v : V) (a : Fraction) :=
  materialize T.vertices (Geometry.read T k) (Geometry.restrict (prizes T k) (farFrom T k u v a))

def muteCost (k : Nat) :=
  Geometry.tableCost k (readCost k) (Geometry.projectCost (readCost k) (farCost k))

theorem mute_spec (d : Data k T I B) (h : Holds k a ρ) (u v : V) :
    Data k (mute T k u v a).out (Cuts.muted I (far I u v ρ)) 0 ∧
      (mute T k u v a).work ≤ muteCost k := by
  let J := Cuts.muted I (far I u v ρ)
  have aux := (prizes_spec d).restrict (far_spec d h u v)
  have f : Positions J.w k (Geometry.projectCost (readCost k) (farCost k))
      (Geometry.restrict (prizes T k) (farFrom T k u v a)) := aux
  have y := read_spec d
  have e : Distances J k (readCost k) (Geometry.read T k) := y
  rw [mute,d.vertices]
  exact ⟨Geometry.table_data (I:=J) e f d.size (Nat.le_refl k) (Nat.le_refl k),Geometry.table_work (I:=J) e f d.size⟩

end Catalog

end Orienteering.Binary
