import Orienteering.BinaryEdgeFees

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

structure TablesForFlow (V : Type) where
  fees : Fees V
  blocks : List (Charge V)

structure Prepared (k b m : Nat) (Y : TablesForFlow V) (g : V × V → Rat)
    (bs : List (Block V)) : Prop where
  edges : Costs k b Y.fees g
  blocks : Paired (Matches k b) Y.blocks bs
  count : bs.length ≤ m

variable {Y : TablesForFlow V}

theorem Prepared.raw (a : Prepared k b m Y g₀ bs) : FlowInput b m g₀ bs :=
  ⟨a.count,weights a.blocks,fun e => (a.edges.holds e).size⟩

theorem Costs.mono (a : Costs k w F g₀) (le : w ≤ b) : Costs k b F g₀ :=
  ⟨a.len,fun e => (a.holds e).mono le⟩

def fareBits (k w c m l n j : Nat) := w+(k+limitBits n l j m w c+1)

def prepare (T : Tables V) (k w c m l n j : Nat)
    (R : ZoneTable V) (p : Fraction) (qs : List (V × V)) (zs : List (Charge V)) :=
  let a := penalty w c m l n j qs.length p zs
  let d := fees T k (limitBits n l j m w c) R a.out
  (⟨TablesForFlow.mk d.out zs,a.work+d.work+4*(qs.length+1)+6⟩ : Eval _)

def prepareCost (k w c m l n j : Nat) :=
  penaltyCost w c m l n j+feesCost k (limitBits n l j m w c)+4*(l+1)+6

theorem prepare_spec (h : Data k T I B) (a : RegionData k R Z) (u : Holds c p L)
    (d : Paired (Matches k w) zs bs) (len : bs.length ≤ m) (e : qs.length ≤ l) (n j : Nat) :
    let z := prepare T k w c m l n j R p qs zs
    Prepared k (fareBits k w c m l n j) m z.out (zoneCost I Z qs n j L bs) bs ∧
    z.work ≤ prepareCost k w c m l n j := by
  obtain ⟨t,v⟩ := penalty_spec u d len e n j
  obtain ⟨f,b⟩ := fees_spec h a t
  simp only [prepare,fareBits,zoneCost]
  exact ⟨⟨f.mono (Nat.le_add_left ..),widen d (Nat.le_add_right ..),len⟩,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add v b)
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ e))) _⟩

end Flow

end Orienteering.Binary
