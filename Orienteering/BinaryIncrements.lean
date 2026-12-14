import Orienteering.BinaryCharge

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}

def row (T : Tables V) (k w : Nat) (f : Period V) :=
  visit (piece T k w f) f.before.roots

def items (g : Frame V) := g.before.roots.map (Discount.piece g.before g.move.1)

theorem row_spec (h : Data k T I B) (d : AtPeriod I w f g) :
    Paired (Matches k w) (row T k w f).out (items g) ∧
    (row T k w f).work ≤ visitCost w (pieceCost k w) ∧ (items g).length ≤ w := by
  simp only [row,d.state.roots,items,List.length_map]
  exact ⟨visit_same (fun v _ => (piece_spec h d v).1),
    visit_work (fun v _ => (piece_spec h d v).2) d.size.roots,d.size.roots⟩

def increments (T : Tables V) (k w : Nat) (fs : List (Period V)) :=
  many (row T k w) fs

def incrementsCost (k w : Nat) := manyCost (3*k) (visitCost w (pieceCost k w)) w

theorem increments_spec (h : Data k T I B) (d : Paired (AtPeriod I w) fs gs)
    (l : gs.length ≤ 3*k) :
    Paired (Matches k w) (increments T k w fs).out (Discount.increments gs) ∧
    (increments T k w fs).work ≤ incrementsCost k w :=
  paired_many (g := items) d l (fun _ _ _ a => row_spec h a)

theorem run_increments (h : Data k T I B)
    (d : DescribesRun I w record (Meter.evaluate I A lam).out) (pos : 0 ≤ lam) :
    let z := increments T k w record.periods
    let xs := Discount.increments (Meter.evaluate I A lam).out.periods
    Paired (Matches k w) z.out xs ∧ z.work ≤ incrementsCost k w ∧
    xs.length ≤ Evaluation.frameRoom I.vertices.length := by
  rw [Meter.evaluate_eq] at d ⊢
  have l := Nat.le_trans (Growth.length_bound I A pos) (Nat.mul_le_mul_left 3 h.size)
  obtain ⟨v,c⟩ := increments_spec h d.periods l
  exact ⟨v,c,Evaluation.frame_room I A pos⟩

end Flow

end Orienteering.Binary
