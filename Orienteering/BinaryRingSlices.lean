import Orienteering.BinaryRingList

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

def slices (T : Tables V) (k b c j : Nat) (I : Instance V) (f : Journal V)
    (q : Fraction) (base : V → Bool) :=
  let a := Mixing.readJournal c f
  let r := fromJournal T k c f
  let z := segments T k b j I (asTree a.out) q base r.out
  (⟨z.out,a.work+r.work+z.work+8*(3*k+1)⟩ : Eval _)

def slicesCost (k b c j : Nat) :=
  Mixing.journalCost c (3*k)+fromCost k c+segmentsCost k b j+8*(3*k+1)

theorem slices_spec (u : Data k T I B)
    (d : DescribesRun I c f (Meter.evaluate I A x).out) (pos : 0 ≤ x)
    (z : Holds b q g) (base : V → Bool) (j : Nat) :
    let t := slices T k b c j I f q base
    t.out = (Evaluation.slices I A x g base j).out ∧ t.work ≤ slicesCost k b c j := by
  have l := periods u A pos
  obtain ⟨e,v⟩ := Mixing.read_journal d l
  obtain ⟨eq,t,m⟩ := from_spec u d pos
  obtain ⟨p,r⟩ := segments_spec u z (link_bound l) m base j
    (Evaluation.blockVisit I.vertices.length j)
  simp only [slices,e]
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add v t) r) _⟩
  rw [p,eq]
  rfl

end Reserves

end Orienteering.Binary
