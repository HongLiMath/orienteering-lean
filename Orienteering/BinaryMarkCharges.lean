import Orienteering.BinaryMarkKeep

namespace Orienteering.Binary

namespace Marks
open Bits Growth Geometry Discount
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L g lam : Rat} {p q a : Fraction}
    {xs ys zs pins flags : List V} {A : V → Bool} {orig u v z : V}
    {H K es qs : List (V × V)} {e : V × V} {Z : Zone V} {d : Landmark.Settings V}
open Flow (Charge Matches)
variable {z₀ : Input V} {bs : List (Discount.Block V)} {ss : List (Charge V)}
    {r : Charge V} {s : Discount.Block V} {ps : List (V × V)}

def weightWidth (k b : Nat) := Forest.capacity k 0 b (3*k)

def charges (z : Input V) (k b : Nat) :=
  let w := weightWidth k b
  let r := region z.table k z.center z.width z.pins []
  let f := Forest.produce z.table k b z.fixed z.price
  let x := Flow.blocks z.table k w r.out [] f.out
  (⟨(f.out,x.out),r.work+f.work+x.work+10⟩ : Eval _)

def chargesCost (k b : Nat) :=
  regionCost k 0+Forest.produceCost k b+Flow.blocksCost k (weightWidth k b) 0+10

theorem reduce_nil (Z : Zone V) : Landmark.reduce Z [] = Z := by
  simp [Landmark.reduce,Landmark.visited]

theorem charges_spec (h : Ready k b z₀ I d) :
    let w := weightWidth k b
    let z := charges z₀ k b
    Forest.DescribesRun I w z.out.1 (Growth.run I d.fixed d.price) ∧
      Paired (Flow.Matches k w) z.out.2 (d.blocks I) ∧ z.work ≤ chargesCost k b ∧
      (d.blocks I).length ≤ Evaluation.frameRoom k := by
  obtain ⟨R,s,t⟩ := h.geom
  obtain ⟨r,c⟩ := region_spec h.data s z₀.center h.pins
    (show ([] : List (V × V)).length ≤ 0 from Nat.le_refl _)
  rw [t,reduce_nil] at r
  obtain ⟨y,u⟩ := Forest.produce_spec h.data h.fixed h.price
  have a := y
  rw [← Meter.evaluate_eq] at a
  obtain ⟨f,g,l⟩ := Flow.block_prices h.data r a h.nonneg
    (show ([] : List (V × V)).length ≤ 0 from Nat.le_refl _) 0
  simp [Bits.zoneBlocks,Evaluation.readBlocks_eq,Zone.pool,Discount.eligible,Discount.free,Meter.evaluate_eq] at f l
  exact ⟨y,f,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c u) g) _,
    Nat.le_trans l (Flow.room_le h.data.size)⟩

end Marks

end Orienteering.Binary
