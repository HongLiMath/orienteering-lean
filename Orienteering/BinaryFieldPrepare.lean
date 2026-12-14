import Orienteering.BinaryFieldStatePoly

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

def prepare (d e : Nat) (T : Tables V) (k n : Nat) (orig v : V) (p : Fraction) :=
  let c := settingFor d e 0
  let w := capacity d e n k
  let r := numbers d e n k p
  let u := states T w (c.ticks n) c.k orig v r.out
  (⟨(r.out,u.out),r.work+u.work+8*(w+1)⟩ : Eval _)

def prepareCost (d e n k : Nat) :=
  let w := capacity d e n k
  numbersCost w+statesCost (settingFor d e 0) n w+8*(w+1)

theorem prepare_spec (h : Data k T I B) (a : Holds k p R) (orig v : V) (d e : Nat) :
    let n := I.vertices.length
    let c := settingFor d e R
    let w := capacity d e n k
    let z := prepare d e T k n orig v p
    Correct w I R c z.out.1 ∧ z.out.2.1 = (c.draft I orig v R).extraPorts ∧
      z.out.2.2 = (c.wholeBook I orig v R).ports ∧ z.work ≤ prepareCost d e n k := by
  obtain ⟨r,t⟩ := numbers_spec a I d e
  obtain ⟨x,y,f⟩ := states_spec (Mixing.widen h (capacity_le d e _ _)) r orig v
  exact ⟨r,x,y,Nat.add_le_add_right (Nat.add_le_add t f) _⟩

theorem prepare_poly (d e : Nat) : Bivariate (prepareCost d e) := by
  intro n k pn pk
  let w := capacity_poly d e pn pk
  exact ((numbers_poly w).plus (states_poly (settingFor d e 0) pn w)).plus
    ((Poly.constant 8).times (w.plus (Poly.constant 1)))

theorem from_radius (d e : Nat) :
    ∃ C D : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (T : Tables V)
      (k : Nat) (B R : Rat) (p : Fraction) (orig v : V), Data k T I B → Holds k p R →
      let c := settingFor d e R
      let z := prepare d e T k I.vertices.length orig v p
      z.out.2.1 = (c.draft I orig v R).extraPorts ∧
      z.out.2.2 = (c.wholeBook I orig v R).ports ∧ z.work ≤ C*(I.vertices.length+k+1)^D := by
  obtain ⟨C,D,t⟩ := Bivariate.uniform (prepare_poly d e)
  refine ⟨C,D,?_⟩
  intro V inst I T k B R p orig v h a
  obtain ⟨_,x,y,c⟩ := prepare_spec h a orig v d e
  exact ⟨x,y,Nat.le_trans c (t _ _)⟩

end Fields

end Orienteering.Binary
