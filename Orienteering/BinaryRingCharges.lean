import Orienteering.BinaryRingPrefix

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

def readCharge (c : Nat) (r : Charge V) : Eval (Discount.Block V) :=
  let z := Mixing.unpack c r.weight
  let y := if 0 ≤ z.out.num then z.out else 0
  have h : 0 ≤ y := by
    unfold y
    split
    · exact Rat.num_nonneg.mp ‹_›
    · exact Rat.le_refl
  ⟨⟨fun v => decide (v ∈ r.members),y,h⟩,z.work+4*(c+1)⟩

def readChargeCost (c : Nat) := Mixing.unpackCost c+4*(c+1)

theorem read_charge (d : Flow.Matches k c r s) :
    (readCharge c r).out = s ∧ (readCharge c r).work ≤ readChargeCost c := by
  have e := funext (Flow.flag_bit d.mask)
  refine ⟨?_,Nat.add_le_add_right (Mixing.unpack_work ..) _⟩
  simp only [readCharge,Mixing.unpack_eq d.weight,if_pos (Rat.num_nonneg.mpr s.pos),e]

theorem read_charges (d : Paired (Flow.Matches k c) rs ss) :
    (visit (readCharge c) rs).out = ss := by
  induction d with
  | nil => rfl
  | cons h _ ih => simp only [visit,(read_charge h).1,ih]

end Reserves

end Orienteering.Binary
