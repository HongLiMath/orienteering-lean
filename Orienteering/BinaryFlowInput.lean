import Orienteering.BinaryFlowTables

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
variable {F : Fees V} {g₀ : V × V → Rat}
variable {Y : TablesForFlow V} {N : Nat}

def inputWidth (k w c N l n j : Nat) :=
  fareBits k w c (Evaluation.frameRoom N) l n j

def fromRecord (T : Tables V) (k w c l n j : Nat) (R : ZoneTable V)
    (p : Fraction) (qs : List (V × V)) (r : Journal V) :=
  let a := blocks T k w R qs r
  let b := prepare T k w c (Evaluation.frameRoom T.vertices.length) l n j R p qs a.out
  (⟨b.out,a.work+b.work+8*(k+1)⟩ : Eval _)

def fromCost (k w c N l n j : Nat) :=
  blocksCost k w l+prepareCost k w c (Evaluation.frameRoom N) l n j+8*(k+1)

theorem from_record (h : Data k T I B) (a : RegionData k R Z) (u : Holds c p L)
    (d : DescribesRun I w record (Meter.evaluate I A lam).out) (pos : 0 ≤ lam)
    (e : qs.length ≤ l) (n j i : Nat) :
    let z := fromRecord T k w c l n j R p qs record
    let bs := zoneBlocks I A lam Z qs i
    let N := I.vertices.length
    Prepared k (inputWidth k w c N l n j) (Evaluation.frameRoom N) z.out
      (zoneCost I Z qs n j L bs) bs ∧ z.work ≤ fromCost k w c N l n j := by
  obtain ⟨v,t,len⟩ := block_prices h a d pos e i
  obtain ⟨b,r⟩ := prepare_spec h a u v len e n j
  simp only [fromRecord,h.vertices]
  exact ⟨b,Nat.add_le_add_right (Nat.add_le_add t r) _⟩

def opening (T : Tables V) (k b c l n j : Nat) (flags : List V) (R : ZoneTable V)
    (q p : Fraction) (qs : List (V × V)) :=
  let w := Forest.capacity k 0 b (3*k)
  let t := Forest.produce T k b flags q
  let v := fromRecord T k w c l n j R p qs t.out
  (⟨(t.out,v.out),t.work+v.work+6⟩ : Eval _)

def openingCost (k b c N l n j : Nat) :=
  Forest.produceCost k b+fromCost k (Forest.capacity k 0 b (3*k)) c N l n j+6

theorem opening_spec (h : Data k T I B) (a : RegionData k R Z) (u : Holds c p L)
    (f : Flags k flags A) (d : Holds b q lam) (pos : 0 ≤ lam)
    (e : qs.length ≤ l) (n j i : Nat) :
    let z := opening T k b c l n j flags R q p qs
    let w := Forest.capacity k 0 b (3*k)
    let bs := zoneBlocks I A lam Z qs i
    let N := I.vertices.length
    DescribesRun I w z.out.1 (Meter.evaluate I A lam).out ∧
    Prepared k (inputWidth k w c N l n j) (Evaluation.frameRoom N) z.out.2
      (zoneCost I Z qs n j L bs) bs ∧ z.work ≤ openingCost k b c N l n j := by
  obtain ⟨r,v⟩ := Forest.produce_spec h f d
  rw [← Meter.evaluate_eq] at r
  obtain ⟨y,t⟩ := from_record h a u r pos e n j i
  exact ⟨r,y,Nat.add_le_add_right (Nat.add_le_add v t) _⟩

end Flow

end Orienteering.Binary
