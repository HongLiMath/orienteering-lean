import Orienteering.BinaryFieldMarked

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

open Carve.Band.Boundary.Generate

def guesses (vs : List V) (j : Nat) :=
  let ps := enumerate vs 418
  let ts := enumerate vs (2*j+1)
  let z := Evaluation.collect (fun u => Evaluation.collect (fun v => Evaluation.collect (fun p =>
    Meter.walk (fun marks => ⟨(⟨u,v,p,marks⟩ : Landmarks.Guess V),6⟩) ts.out)
      ps.out) vs) vs
  let w := Evaluation.charged (ps.work+ts.work+6) z
  (⟨w.out,w.work⟩ : Eval _)

omit [DecidableEq V] in
theorem guesses_spec (I : Instance V) (j : Nat) :
    let z := guesses I.vertices j
    z.out = Landmarks.guesses I j ∧ z.work ≤ Evaluation.guessWork j I.vertices.length ∧
      z.out.length ≤ Landmarks.guessCount I.vertices.length j := by
  obtain ⟨e,h⟩ := Evaluation.guess_spec I j
  have f := Landmarks.guesses_bound I j
  rw [← e] at f
  exact ⟨e,h.work,f⟩

def extended (T : Tables V) (k m j : Nat) (orig : V) (p r q a : Fraction) :=
  let gs := guesses T.vertices j
  let z := many (fun u => many (fun v =>
    many (marked T k m orig u v p r q a) gs.out) T.vertices) T.vertices
  (⟨z.out,gs.work+z.work+8⟩ : Eval _)

def extendedCost (k n m j : Nat) :=
  let x := flagBound n m*(n*n)
  let y := Landmarks.guessCount n j
  let l := manyCost y (markedCost k n m) x
  Evaluation.guessWork j n+manyCost n (manyCost n l (y*x)) (n*(y*x))+8

theorem extended_spec (d : Data k T I B) (h : Holds k p R) (s : Holds k r cfg.width)
    (l : Holds k q (Accuracy.extent I cfg.width)) (f : Holds k a (cfg.step I.vertices.length))
    (t : cfg.ticks I.vertices.length ≤ k) (e : 2*cfg.k+5 ≤ k) (orig : V) :
    let n := I.vertices.length
    let z := extended T k (cfg.ticks n) cfg.k orig p r q a
    z.out = cfg.cutStates I orig R ∧ z.work ≤ extendedCost k n (cfg.ticks n) cfg.k := by
  obtain ⟨gs,b,_⟩ := guesses_spec I cfg.k
  have w := Catalog.many_of (Nat.le_refl I.vertices.length) (fun u _ =>
    Catalog.many_of (Nat.le_refl I.vertices.length) (fun v _ =>
      Catalog.many_of (Landmarks.guesses_bound I cfg.k) (fun g z =>
        marked_spec d h s l f t e orig u v z)))
  simp only [extended,d.vertices,gs]
  exact ⟨Catalog.paired_eq w.1,Nat.add_le_add_right (Nat.add_le_add b w.2.1) _⟩

end Fields

end Orienteering.Binary
