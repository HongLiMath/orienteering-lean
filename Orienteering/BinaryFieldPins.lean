import Orienteering.BinaryFieldScreen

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
open Discount
open Growth.Completion.Restricted.Series.Loops.Regions.Search (Evaluation.guess_lengths)
variable {cfg : Landmarks.Config} {g : Landmarks.Guess V} {β : Rat} {r : Fraction}

def pins (u v : V) (g : Landmarks.Guess V) := [u,v] ++ route g.u g.v g.marks

theorem pin_spec (e : g.marks.length ≤ 2*cfg.k+1) (s : 2*cfg.k+5 ≤ k) (u v : V) :
    Forest.Flags k (pins u v g) (g.taskOf cfg u v).activeSet := by
  constructor
  · simp only [pins,route,List.length_append,List.length_cons,List.length_nil]
    omega
  intro z
  change z ∈ [u,v] ++ route g.u g.v g.marks ↔
    Landmarks.active (terminals u v) g.u g.v g.marks z = true
  simp [Landmarks.active,terminals,or_assoc]

def interior (T : Tables V) (k : Nat) (orig u v : V) (p r q : Fraction) (g : Landmarks.Guess V) :=
  let a := adjust T k (inside T k orig u v p)
  let b := screen a.out k u r q g
  (⟨b.out,a.work+b.work+6⟩ : Eval _)

def interiorCost (k : Nat) := adjustCost k (insideCost k)+screenCost k+6

theorem interior_spec (d : Data k T I B) (h : Holds k p R) (s : Holds k r cfg.width)
    (l : Holds k q (Accuracy.extent I cfg.width)) (orig u v : V) (e : g.points.length ≤ 418) :
    Data k (interior T k orig u v p r q g).out (g.interior cfg I orig u v R) 0 ∧
    (interior T k orig u v p r q g).work ≤ interiorCost k := by
  obtain ⟨f,t⟩ := adjust_spec d (inside_spec d h orig u v)
  have l' : Holds k q (Accuracy.extent (Cuts.muted I (Cuts.middle I orig u v R)) cfg.width) := l
  obtain ⟨z,t'⟩ := screen_spec f s l' u e
  exact ⟨z,Nat.add_le_add_right (Nat.add_le_add t t') _⟩

end Fields

end Orienteering.Binary
