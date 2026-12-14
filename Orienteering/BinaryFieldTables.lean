import Orienteering.BinaryFieldAvailable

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

def adjust (T : Tables V) (k : Nat) (test : V → Eval Bool) :=
  materialize T.vertices (Geometry.read T k) (Geometry.restrict (prizes T k) test)

def adjustCost (k c : Nat) :=
  Geometry.tableCost k (readCost k) (Geometry.projectCost (readCost k) c)

theorem adjust_spec (d : Data k T I B) (s : Checks c test A) :
    Data k (adjust T k test).out (Cuts.muted I A) 0 ∧
    (adjust T k test).work ≤ adjustCost k c := by
  let J := Cuts.muted I A
  have r : Positions J.w k (Geometry.projectCost (readCost k) c)
      (Geometry.restrict (prizes T k) test) := (prizes_spec d).restrict s
  have y := read_spec d
  have e : Distances J k (readCost k) (Geometry.read T k) := y
  rw [adjust,d.vertices]
  exact ⟨Geometry.table_data (I:=J) e r d.size (Nat.le_refl k) (Nat.le_refl k),
    Geometry.table_work (I:=J) e r d.size⟩

def project (T : Tables V) (k : Nat) (u : V) (test : V → Eval Bool) :=
  materialize T.vertices (Geometry.focus (Geometry.read T k) u test)
    (Geometry.restrict (prizes T k) test)

def projectCost (k c : Nat) :=
  Geometry.tableCost k (Geometry.focusCost (readCost k) c) (Geometry.projectCost (readCost k) c)

theorem project_spec (d : Data k T I B) (s : Checks c test A) (u : V) :
    Data k (project T k u test).out (focused I u A) 0 ∧
    (project T k u test).work ≤ projectCost k c := by
  let J := focused I u A
  have r : Positions J.w k (Geometry.projectCost (readCost k) c)
      (Geometry.restrict (prizes T k) test) := (prizes_spec d).restrict s
  have e := (read_spec d).focus s u
  rw [project,d.vertices]
  exact ⟨Geometry.table_data (I:=J) e r d.size (Nat.le_refl k) (Nat.le_refl k),
    Geometry.table_work (I:=J) e r d.size⟩

def localTable (T : Tables V) (k : Nat) (orig u v : V) (p : Fraction) (lo hi : List V) :=
  adjust T k (available T k orig u v p lo hi)

theorem local_spec (d : Data k T I B) (h : Holds k p R) (orig u v : V)
    (s : lo.length ≤ k) (t : hi.length ≤ k) :
    Data k (localTable T k orig u v p lo hi).out (Landmarks.localRewards I orig u v R lo hi) 0 ∧
      (localTable T k orig u v p lo hi).work ≤ adjustCost k (availableCost k) :=
  adjust_spec d (available_spec d h orig u v s t)

end Fields

end Orienteering.Binary
