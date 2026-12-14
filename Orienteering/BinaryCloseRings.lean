import Orienteering.BinaryRingSlices

namespace Orienteering.Binary

namespace Reserves
open Bits Growth Growth.Param
open Discount (Trip)
open Growth.Completion.Restricted.Series.Loops (Scheme)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Forest (Journal DescribesRun)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η : Rat} {p q : Fraction}
    {f : Journal V} {a : Growth.Record V} {A base : V → Bool}
    {cfg : Scheme V} {plan : Completion.Plan V}
    {es : List (V × V)} {xs : List V} {tree : Wood V} {s : Discount.Block V}
    {θ : Rat × Rat}
open Discount.Reserve Discount.Recovery
open Flow (Charge)
variable {r : Charge V} {rs : List (Charge V)} {ss : List (Discount.Block V)}

def finish (xs : List V) (n : Nat) (us : List (Slice V)) :=
  let v := triples Ring.mk xs us us
  let r := Evaluation.makeSystems v.out n
  let w := Meter.walk (Meter.walk Evaluation.makeTrip) r.out
  (⟨w.out,v.work+r.work+6+w.work+4⟩ : Eval _)

theorem finish_spec (I : Instance V) (A : V → Bool) (pos : 0 ≤ x)
    (g : Rat) (base : V → Bool) (n j : Nat) :
    let z := finish I.vertices n (Evaluation.slices I A x g base j).out
    z.out = (Evaluation.closeRings I A x g base n j).out ∧
      z.work ≤ Evaluation.closeCost I.vertices.length j n := by
  refine ⟨rfl,Nat.le_trans ?_ (Evaluation.close_le I A pos g base n j)⟩
  simp only [finish,Evaluation.closeRings,Evaluation.rings]
  omega

def closeRings (T : Tables V) (k b c j n : Nat) (I : Instance V) (f : Journal V)
    (q : Fraction) (base : V → Bool) :=
  let u := slices T k b c j I f q base
  let z := finish T.vertices n u.out
  (⟨z.out,Mixing.overhead k c j*(u.work+z.work+4)⟩ : Eval _)

def closeCost (N k b c j n : Nat) :=
  Mixing.overhead k c j*(slicesCost k b c j+Evaluation.closeCost N j n+4)

theorem close_spec (u : Data k T I B) (d : DescribesRun I c f (Meter.evaluate I A x).out)
    (pos : 0 ≤ x) (z : Holds b q g) (base : V → Bool) (j n : Nat) :
    let t := closeRings T k b c j n I f q base
    t.out = (Evaluation.closeRings I A x g base n j).out ∧
      t.work ≤ closeCost I.vertices.length k b c j n := by
  obtain ⟨e,w⟩ := slices_spec u d pos z base j
  obtain ⟨a,y⟩ := finish_spec I A pos g base n j
  simp only [closeRings,e,u.vertices]
  exact ⟨a,Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add w y) _)⟩

end Reserves

end Orienteering.Binary
