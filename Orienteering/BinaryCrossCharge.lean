import Orienteering.BinaryInputPoly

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
variable {K : Rat} {ps : Discount.Prices V} {st : Block V × Rat}

def cross (k : Nat) (z : Charge V) (e : V × V) :=
  let a := decide (e.1 ∈ z.members)
  let d := decide (e.2 ∈ z.members)
  (⟨if a = d then zero else input 0 1,8*(k+1)*(k+1)+6⟩ : Eval _)

def crossCost (k : Nat) := 8*(k+1)*(k+1)+6

theorem cross_spec (a : Matches k b z s) (e : V × V) :
    Holds 0 (cross k z e).out (Discount.crosses s e) ∧
    (cross k z e).work ≤ crossCost k := by
  simp only [cross,Discount.crosses,flag_bit a.mask]
  constructor
  · split
    · exact Holds.zero _
    · exact Holds.of_input (Size.one _)
  · exact Nat.le_refl _

abbrev Price (V : Type) := Charge V × Fraction

structure Tagged (k b c : Nat) (z : Price V) (s : Block V × Rat) : Prop where
  charge : Matches k b z.1 s.1
  value : Holds c z.2 s.2

def reduction (k b c l : Nat) (p : Fraction) (e : V × V) (z : Price V) :=
  let v := rsub (c+l+1+1) z.2 p
  let d := rmul (b+(c+l+1)+1) z.1.weight v.out
  let t := cross k z.1 e
  let a := rmul (b+(c+l+1)+0+1) d.out t.out
  (⟨a.out,v.work+d.work+t.work+a.work+12⟩ : Eval _)

def reductionCost (k b c l : Nat) :=
  (addCost (c+l+1+1)+2)+mulCost (b+(c+l+1)+1)+crossCost k+mulCost (b+(c+l+1)+0+1)+12

theorem reduction_spec {z : Price V} (u : Holds l p K) (e : V × V) (a : Tagged k b c z st) :
    Holds (b+(c+l+1)) (reduction k b c l p e z).out
      (st.1.weight*(st.2-K)*Discount.crosses st.1 e) ∧
    (reduction k b c l p e z).work ≤ reductionCost k b c l := by
  obtain ⟨t,r⟩ := cross_spec a.charge e
  have d := a.value.sub u (Nat.le_refl _)
  have v := a.charge.weight.mul d (Nat.le_refl _)
  simp only [reduction,reductionCost]
  exact ⟨v.mul t (Nat.le_refl _),Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (rsub_work ..) (rmul_work ..)) r) (rmul_work ..)) _⟩

end Flow

end Orienteering.Binary
