import Orienteering.BinaryFieldCountPoly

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
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {cfg : Landmarks.Config} {g : Landmarks.Guess V} {β : Rat} {r : Fraction}
variable {d e : Nat}
open Landmarks (settingFor)

/-- The ordinary and marked searches have different upper limits and
different mesh sizes. Both use the same input radius. -/
structure Numbers where
  rad : Fraction
  lim : Fraction
  step : Fraction
  width : Fraction
  top : Fraction
  mesh : Fraction

structure Correct (k : Nat) (I : Instance V) (R : Rat) (cfg : Landmarks.Config)
    (a : Numbers) : Prop where
  rad : Holds k a.rad R
  lim : Holds k a.lim (Accuracy.extent I R)
  step : Holds k a.step (Accuracy.stepSize I R)
  width : Holds k a.width cfg.width
  top : Holds k a.top (Accuracy.extent I cfg.width)
  mesh : Holds k a.mesh (cfg.step I.vertices.length)
  ordinary : Accuracy.times I.vertices.length ≤ k
  ticks : cfg.ticks I.vertices.length ≤ k
  pins : 2*cfg.k+5 ≤ k

def capacity (d e n k : Nat) :=
  let c := settingFor d e 0
  k+(d+1)+12*(n+1)+128*(n+1)+Accuracy.scale n+c.factor n+
    Accuracy.times n+c.ticks n+(2*c.k+5)

def numbers (d e n k : Nat) (p : Fraction) :=
  let c := settingFor d e 0
  let w := capacity d e n k
  let l := Geometry.times w (12*(n+1)) ⟨p,0⟩
  let g := divideBy w (divideBy w ⟨p,0⟩ (128*(n+1))) (Accuracy.scale n)
  let r := Geometry.times w (d+1) ⟨p,0⟩
  let t := Geometry.times w (12*(n+1)) r
  let m := divideBy w r (c.factor n)
  (⟨Numbers.mk p l.out g.out r.out t.out m.out,
    l.work+g.work+r.work+t.work+m.work+64*(w+1)*(w+1)⟩ : Eval _)

def numbersCost (w : Nat) :=
  let c := timesCost w 0
  c+divideByCost w (divideByCost w 0)+c+timesCost w c+divideByCost w c+64*(w+1)*(w+1)

omit [DecidableEq V] in
theorem extent_value {a₀ : Eval Fraction} (I : Instance V) (h : Value k c a₀ R)
    (t : 12*(I.vertices.length+1)+k ≤ w) :
    Value w (timesCost w c) (Geometry.times w (12*(I.vertices.length+1)) a₀)
      (Accuracy.extent I R) := by
  have f := (h.times (Nat.le_refl _) t).bound t
  rw [Rat.natCast_mul] at f
  exact f

omit [DecidableEq V] in
theorem step_value (I : Instance V) (h : Holds k p R)
    (t : k+128*(I.vertices.length+1)+Accuracy.scale I.vertices.length ≤ w) :
    Value w (divideByCost w (divideByCost w 0))
      (divideBy w (divideBy w ⟨p,0⟩ (128*(I.vertices.length+1))) (Accuracy.scale I.vertices.length))
      (Accuracy.stepSize I R) := by
  have f := (Lanes.base h).divideBy (Nat.le_refl (128*(I.vertices.length+1)))
    (show k+128*(I.vertices.length+1) ≤ w by omega)
  have y := (f.divideBy (Nat.le_refl _) t).bound t
  rw [Rat.natCast_mul] at y
  exact y

end Fields

end Orienteering.Binary
