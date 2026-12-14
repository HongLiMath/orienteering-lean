import Orienteering.BinaryRingSegment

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

def fromJournal (T : Tables V) (k c : Nat) (f : Journal V) :=
  let z := Flow.increments T k c f.periods
  let t := visit (readCharge c) z.out
  (⟨t.out,z.work+t.work+6⟩ : Eval _)

def fromCost (k c : Nat) :=
  Flow.incrementsCost k c+visitCost (Evaluation.frameRoom k) (readChargeCost c)+6

theorem from_spec (u : Data k T I B)
    (d : DescribesRun I c f (Meter.evaluate I A x).out) (pos : 0 ≤ x) :
    let z := fromJournal T k c f
    z.out = Discount.increments (Meter.evaluate I A x).out.periods ∧
      z.work ≤ fromCost k c ∧ z.out.length ≤ Evaluation.frameRoom k := by
  obtain ⟨r,t,l⟩ := Flow.run_increments u d pos
  have m := Nat.le_trans l (Flow.room_le u.size)
  have e := Nat.le_trans (Nat.le_of_eq r.length) m
  have a (y : Charge V) : (readCharge c y).work ≤ readChargeCost c :=
    Nat.add_le_add_right (Mixing.unpack_work ..) _
  have v := visit_work (f:=readCharge c) (fun x _=>a x) e
  simp only [fromJournal,read_charges r]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add t v) _,m⟩

end Reserves

end Orienteering.Binary
