import Orienteering.BinaryFieldPlain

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

def screenTest (T : Tables V) (k : Nat) (u z : V) (p q : Fraction) (xs : List V) (v : V) :=
  let w := testWidth k
  let y := Geometry.lt w (Geometry.times w 104 ⟨p,0⟩) (Geometry.read T k z v)
  let a := someTrue (fun x => within T k x p v) xs
  let b := within T k u q v
  (⟨(y.out || a.out) && b.out,y.work+a.work+b.work+8⟩ : Eval _)

def screenTestCost (k : Nat) :=
  let w := testWidth k
  cmpCost w (timesCost w 0) (readCost k)+Geometry.chooseCost 418 (withinCost k)+withinCost k+8

theorem screen_test (d : Data k T I B) (s : Holds k p β)
    (l : Holds k q (Accuracy.extent I β)) (u z : V) (e : xs.length ≤ 418) :
    Checks (screenTestCost k) (screenTest T k u z p q xs) (Landmark.filterAt I u z β xs) := by
  intro v
  let w := testWidth k
  have t : 104+k ≤ w := by unfold w testWidth;omega
  have y := ((Lanes.base s).times (Nat.le_refl 104) t).lt
    (read_spec d z v) t (show k ≤ w by omega)
  have ch : Checks (withinCost k) (fun x => within T k x p v)
      (fun x => decide (I.d x v ≤ β)) := fun x => within_spec d s x v
  obtain ⟨h,f⟩ := ch.someTrue e
  obtain ⟨a,b⟩ := within_spec d l u v
  constructor
  · unfold w at y
    simp only [screenTest,Landmark.filterAt,Landmark.retain,h,a,y.eq,ball]
    rfl
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add y.work f) b) _

def screen (T : Tables V) (k : Nat) (u : V) (p q : Fraction) (g : Landmarks.Guess V) :=
  project T k u (screenTest T k u g.u p q g.points)

def screenCost (k : Nat) := projectCost k (screenTestCost k)

theorem screen_spec (d : Data k T I B) (s : Holds k p cfg.width)
    (l : Holds k q (Accuracy.extent I cfg.width)) (u : V) (e : g.points.length ≤ 418) :
    Data k (screen T k u p q g).out (g.data cfg I u) 0 ∧
    (screen T k u p q g).work ≤ screenCost k :=
  project_spec d (screen_test d s l u g.u e) u

end Fields

end Orienteering.Binary
