import Orienteering.BinaryBlockLoad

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
variable {cs ds : List (Price V)} {pr : Price V}

def clip (w : Nat) (p q : Fraction) :=
  let a := atMost (w+1) q zero
  let d := atMost (w+1) p q
  let z := if a.out then zero else if d.out then p else q
  (⟨z,a.work+d.work+6⟩ : Eval _)

def clipCost (w : Nat) := lessCost (w+1)+lessCost (w+1)+10

theorem clip_bound (u : Holds w p K) (d : Holds w q x) :
    Represents (clip w p q).out (Discount.clip K x) ∧
    (clip w p q).work ≤ clipCost w := by
  simp only [clip,Discount.clip,d.le (Holds.zero w),u.le d]
  constructor
  · split
    · exact zero_rep
    split
    · exact u.rep
    · exact d.rep
  · simp only [atMost,less_work,clipCost]; omega

def adjust (k c l n : Nat) (p : Fraction) (es : List (V × V)) (z : Price V) :=
  let u := shift k n z.1 es
  let v := radd (c+(n+1+1)+1+1) z.2 u.out
  let r := clip (l+(c+(n+1+1)+1)) p v.out
  (⟨(z.1,r.out),u.work+v.work+r.work+8⟩ : Eval _)

def adjustCost (k c l n : Nat) :=
  shiftCost k n+addCost (c+(n+1+1)+1+1)+clipCost (l+(c+(n+1+1)+1))+8

def Assigned (k b : Nat) (z : Price V) (s : Block V × Rat) : Prop :=
  Matches k b z.1 s.1 ∧ Represents z.2 s.2

def adjusted (K : Rat) (es : List (V × V)) (a : Block V × Rat) :=
  (a.1,Discount.clip K (a.2+Discount.shift a.1 es))

theorem adjust_spec (u : Holds l p K) (e : es.length ≤ n) (d : Tagged k b c pr st) :
    Assigned k b (adjust k c l n p es pr).out (adjusted K es st) ∧
    (adjust k c l n p es pr).work ≤ adjustCost k c l n := by
  obtain ⟨s,r⟩ := shift_spec d.charge e
  have v := d.value.add s (Nat.le_refl _)
  obtain ⟨a,h⟩ := clip_bound (u.mono (Nat.le_add_right l (c+(n+1+1)+1)))
    (v.mono (Nat.le_add_left ..))
  simp only [adjust,adjusted,Assigned,adjustCost]
  exact ⟨⟨d.charge,a⟩,Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add r (radd_work ..)) h) _⟩

end Flow

end Orienteering.Binary
