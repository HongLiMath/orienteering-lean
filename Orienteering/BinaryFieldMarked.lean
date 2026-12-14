import Orienteering.BinaryFieldPins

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

def marked (T : Tables V) (k m : Nat) (orig u v : V) (p r q a : Fraction) (g : Landmarks.Guess V) :=
  let x := interior T k orig u v p r q g
  let z := probe T x.out k m orig p q a (pins u v g)
  (⟨z.out,x.work+z.work+16*(k+1)⟩ : Eval _)

def markedCost (k n m : Nat) := interiorCost k+probeCost k n m+16*(k+1)

theorem marked_spec (d : Data k T I B) (h : Holds k p R) (s : Holds k r cfg.width)
    (l : Holds k q (Accuracy.extent I cfg.width)) (f : Holds k a (cfg.step I.vertices.length))
    (t : cfg.ticks I.vertices.length ≤ k) (e : 2*cfg.k+5 ≤ k)
    (orig u v : V) (m₀ : g ∈ Landmarks.guesses I cfg.k) :
    let n := I.vertices.length
    let z := marked T k (cfg.ticks n) orig u v p r q a g
    let y := (g.flags cfg I orig u v R).flatMap (positions I orig R)
    Paired Eq z.out y ∧ z.work ≤ markedCost k n (cfg.ticks n) ∧
      y.length ≤ flagBound n (cfg.ticks n)*(n*n) := by
  obtain ⟨b,c⟩ := Evaluation.guess_lengths (cnf:=cfg) m₀
  obtain ⟨u₁,t₁⟩ := interior_spec d h s l orig u v b
  obtain ⟨y,t₂,v₁⟩ := probe_spec d u₁ h l f (pin_spec c e u v) t (by omega)
    (g.flag_count cfg I orig u v R) orig
  exact ⟨y,Nat.add_le_add_right (Nat.add_le_add t₁ t₂) _,v₁⟩

end Fields

end Orienteering.Binary
