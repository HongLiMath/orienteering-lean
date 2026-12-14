import Orienteering.BinaryInspectCharges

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
variable {R : ZoneTable V}

def blocks (T : Tables V) (k w : Nat) (R : ZoneTable V)
    (qs : List (V × V)) (record : Journal V) :=
  let a := increments T k w record.periods
  let d := inspect T k R qs a.out
  (⟨d.out,a.work+d.work+6⟩ : Eval _)

def blocksCost (k w n : Nat) :=
  incrementsCost k w+testCost k n (Evaluation.frameRoom k)+6

theorem room_le (e : n ≤ k) : Evaluation.frameRoom n ≤ Evaluation.frameRoom k :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 3 e) e

theorem block_prices (h : Data k T I B) (a : RegionData k R Z)
    (d : DescribesRun I w record (Meter.evaluate I A lam).out) (pos : 0 ≤ lam)
    (l : qs.length ≤ n) (j : Nat) :
    let z := blocks T k w R qs record
    let vs := zoneBlocks I A lam Z qs j
    Paired (Matches k w) z.out vs ∧ z.work ≤ blocksCost k w n ∧
    vs.length ≤ Evaluation.frameRoom I.vertices.length := by
  obtain ⟨b,c,len⟩ := run_increments h d pos
  obtain ⟨u,m⟩ := a.inspect_spec h b l (Nat.le_trans len (room_le h.size))
  simp only [zoneBlocks,Evaluation.readBlocks_eq,Zone.pool,Discount.eligible]
  exact ⟨u,Nat.add_le_add_right (Nat.add_le_add c m) 6,
    Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filter_le ..) len)⟩

omit [DecidableEq V] in
theorem widen (d : Paired (Matches k w) zs bs) (l : w ≤ b) :
    Paired (Matches k b) zs bs := by
  induction d with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨a.mask,a.weight.mono l⟩ ih

omit [DecidableEq V] in
theorem weights (d : Paired (Matches k w) zs bs) : ∀ x ∈ bs, Size w x.weight := by
  induction d with
  | nil => simp
  | cons a _ ih => exact List.forall_mem_cons.mpr ⟨a.weight.size,ih⟩

end Flow

end Orienteering.Binary
