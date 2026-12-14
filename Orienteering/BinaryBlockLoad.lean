import Orienteering.BinaryQuote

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

theorem diagonal {X : Type} (xs : List X) : Paired Eq xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

theorem fixed_sum {X : Type} {xs : List X} {f : X → Eval Fraction} {g : X → Rat}
    (u : ∀ x, Holds b (f x).out (g x) ∧ (f x).work ≤ c) (l : xs.length ≤ m) :
    let w := (b+1)*m
    Holds w (total w f xs).out (DP.total g xs) ∧
    (total w f xs).work ≤ sumCost w m c :=
  sum_spec (diagonal xs) (fun _ _ e => by subst_vars; exact u _) l

def tally (k m : Nat) (z : Charge V) (es : List (V × V)) :=
  total m (cross k z) es

theorem tally_spec (u : Matches k b z s) (h : es.length ≤ m) :
    Holds m (tally k m z es).out (Discount.load s es) ∧
    (tally k m z es).work ≤ sumCost m m (crossCost k) := by
  have a := fixed_sum (cross_spec u) h
  simpa only [tally,Discount.load,Nat.zero_add,Nat.one_mul] using a

def shift (k m : Nat) (z : Charge V) (es : List (V × V)) :=
  let a := tally k m z es
  let d := rsub (m+1+1+1) a.out (input 1 2)
  (⟨d.out,a.work+d.work+4⟩ : Eval _)

def shiftCost (k m : Nat) := sumCost m m (crossCost k)+(addCost (m+1+1+1)+2)+4

theorem shift_spec (u : Matches k b z s) (h : es.length ≤ m) :
    Holds (m+1+1) (shift k m z es).out (Discount.shift s es) ∧
    (shift k m z es).work ≤ shiftCost k m := by
  obtain ⟨d,c⟩ := tally_spec u h
  simp only [shift,Discount.shift,shiftCost]
  exact ⟨d.sub (Holds.of_input Size.two) (Nat.le_refl _),
    Nat.add_le_add_right (Nat.add_le_add c (rsub_work ..)) _⟩

end Flow

end Orienteering.Binary
