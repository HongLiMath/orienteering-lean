import Orienteering.BinaryAdjustPrice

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

def renew (k c l n : Nat) (p : Fraction) (es : List (V × V)) (cs : List (Price V)) :=
  visit (adjust k c l n p es) cs

def renewCost (k c l n m : Nat) := visitCost m (adjustCost k c l n)

theorem renew_spec (u : Holds l p K) (e : es.length ≤ n)
    (d : Paired (Tagged k b c) cs ps) (len : ps.length ≤ m) (j : Nat) :
    Paired (Assigned k b) (renew k c l n p es cs).out
      (Discount.Recovery.Fraction.renew K j es ps).out ∧
    (renew k c l n p es cs).work ≤ renewCost k c l n m := by
  rw [(Discount.Recovery.Fraction.renew_spec ..).1]
  exact visit_spec (Q := Assigned k b) (f := adjust k c l n p es) (g := adjusted K es)
    d (fun _ _ z => adjust_spec u e z) len

omit [DecidableEq V] in
theorem retag (d : Paired (Assigned k b) cs ps) (a : PriceBounds m b c ps) :
    Paired (Tagged k b c) cs ps := by
  have v := a.value
  clear a
  induction d with
  | nil => exact .nil
  | cons z _ ih =>
    obtain ⟨h,l⟩ := List.forall_mem_cons.mp v
    exact .cons ⟨z.1,⟨z.2,h⟩⟩ (ih l)

def initial (zs : List (Charge V)) :=
  (⟨zs.map (fun z => (z,zero)),6*zs.length+2⟩ : Eval _)

omit [DecidableEq V] in
theorem initial_spec (a : Paired (Matches k b) zs bs) (l : bs.length ≤ m) :
    Paired (Assigned k b) (initial zs).out (Discount.initial bs) ∧
    (initial zs).work ≤ 6*m+2 := by
  have len := Nat.le_trans (Nat.le_of_eq a.length) l
  refine ⟨?_,Nat.add_le_add_right (Nat.mul_le_mul_left 6 len) 2⟩
  clear len l
  induction a with
  | nil => exact .nil
  | cons d _ ih => exact .cons ⟨d,zero_rep⟩ ih

end Flow

end Orienteering.Binary
