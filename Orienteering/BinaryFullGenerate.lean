import Orienteering.BinaryFullArms

namespace Orienteering.Binary

namespace Complete
open Bits Refine
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
open Calibration (stepsize breadth level)
variable {k n m b : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B R : Rat} {p : Fraction}
    {S : Refined V} {s t x y : V}

def generate (T : Tables V) (S : Refined V) (n k : Nat) (ok : Sources T S n k) (s t : V) :=
  let ps := T.vertices.filter fun v => decide (v ≠ s ∧ v ≠ t)
  let z := visit (atVertex T S n k ok s t) ps
  (⟨z.out,z.work+12*(k+1)*(n+1)⟩ : Eval _)

def generateCost (n k : Nat) :=
  visitCost n (vertexCost n k)+12*(k+1)*(n+1)

theorem generate_spec (d : Data k T I B) (f : SubData k S I) (ok : Sources T S I.vertices.length k)
    (s t : V) :
    let z := generate T S I.vertices.length k ok s t
    z.out = allBatches I s t (pivots I s t) ∧ z.work ≤ generateCost I.vertices.length k := by
  have e := vertex_spec d f ok s t
  have l : (pivots I s t).length ≤ I.vertices.length := List.length_filter_le ..
  have w := visit_work (f:=atVertex T S I.vertices.length k ok s t) (fun x _ => (e x).2) l
  have a : (fun u => (atVertex T S I.vertices.length k ok s t u).out) =
      (fun u => BatchPair.mk u (batches Calibration.choice I s u) (batches Calibration.choice I u t)) :=
    funext fun u => (e u).1
  simp only [generate,d.vertices,visit_out,a,allBatches,pivots]
  exact ⟨trivial,Nat.add_le_add_right w _⟩

open Poly

theorem generate_poly : Bivariate generateCost := by
  intro n k pn pk
  let h := pk.plus (constant 1)
  let c := pn.plus (constant 1)
  let d := (((read_poly pk).plus (less_poly h)).plus ((parts_poly pn pk).plus
    (constant 1))).plus (constant 8)
  let u := (visit_poly (pn.times pn) d).plus (((constant 16).times c).times c)
  exact (visit_poly pn ((u.plus u).plus (constant 6))).plus (((constant 12).times h).times c)

end Complete

end Orienteering.Binary
