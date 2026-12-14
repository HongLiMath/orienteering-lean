import Orienteering.BinaryRingBlocks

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

def segments (T : Tables V) (k b j : Nat) (I : Instance V) (tree : Wood V)
    (q : Fraction) (base : V → Bool) (ss : List (Discount.Block V)) :=
  let z := visit (first T k (firstWidth k b) j I tree q base) ss
  (⟨z.out.filterMap id,z.work+8*(ss.length+1)⟩ : Eval _)

def segmentsCost (k b j : Nat) :=
  visitCost (Evaluation.frameRoom k) (firstCost k (firstWidth k b) j)+8*(Evaluation.frameRoom k+1)

theorem segments_spec (u : Data k T I B) (z : Holds b q g)
    (l : tree.links.length ≤ 3*k) (a : ss.length ≤ Evaluation.frameRoom k)
    (base : V → Bool) (j i : Nat) :
    let v := segments T k b j I tree q base ss
    v.out = (Meter.walk (Evaluation.firstSlice I tree g base i) ss).out.filterMap id ∧
      v.work ≤ segmentsCost k b j := by
  have work := visit_work (f:=first T k (firstWidth k b) j I tree q base)
    (fun s _ => (first_spec u z l base s j i).2) a
  constructor
  · simp only [segments,visit_out,Meter.walk_out,(first_spec u z l base _ j i).1]
  · exact Nat.add_le_add work (Nat.mul_le_mul_left 8 (Nat.succ_le_succ a))

def asTree (a : Growth.Record V) : Wood V := ⟨a.last.rep,Growth.edges a⟩

theorem periods (u : Data k T I B) (A : V → Bool) (pos : 0 ≤ x) :
    (Meter.evaluate I A x).out.periods.length ≤ 3*k := by
  rw [Meter.evaluate_eq]
  exact Nat.le_trans (Growth.length_bound I A pos) (Nat.mul_le_mul_left 3 u.size)

omit [DecidableEq V] in
theorem link_bound (l : a.periods.length ≤ 3*k) : (asTree a).links.length ≤ 3*k :=
  Nat.le_trans (List.length_filterMap_le ..) l

end Reserves

end Orienteering.Binary
