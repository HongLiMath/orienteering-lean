import Orienteering.BinarySnapshotAt

namespace Orienteering.Binary

namespace Mixing
open Bits Growth Flow
open Forest (Period Journal AtPeriod DescribesRun)
open Growth.Param (Wood)
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w h t N : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B L x η : Rat} {p q : Fraction}
    {f g : Journal V} {a d : Growth.Record V} {fs : List (Period V)} {gs : List (Frame V)}
    {u : Period V} {v : Frame V} {plan : Completion.Plan V}
    {es : List (V × V)} {flags : List V} {A : V → Bool}
    {π : Fraction × Fraction} {θ : Rat × Rat}

/-- Copy at most n low bits into Lean's binary natural number format.
In particular no running time depends on unused high zeroes. -/
def numeral : Nat → Word → Nat
  | 0,_ => 0
  | n+1,xs => digit (low xs)+2*numeral n xs.tail

theorem numeral_eq {xs : Word} (u : Fits n xs) : numeral n xs = val xs := by
  induction n generalizing xs with
  | zero => exact u.base.symm
  | succ n ih => rw [numeral,ih u.tail,← split_val]

theorem numeral_lt (n : Nat) (xs : Word) : numeral n xs < 2^n := by
  induction n generalizing xs with
  | zero => simp [numeral]
  | succ n ih =>
    rw [numeral,Nat.pow_succ]
    have := ih xs.tail
    have := digit_le (low xs)
    omega

theorem fits_take (n : Nat) (xs : Word) : Fits n (xs.take n) :=
  Nat.lt_of_lt_of_le (val_lt _) (pow_mono (by rw [List.length_take]; exact Nat.min_le_left ..))

theorem numeral_take (n : Nat) (xs : Word) : numeral n xs = val (xs.take n) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil =>
      rw [numeral,ih]
      simp [low,digit,val]
    | cons x xs => simp only [numeral,List.tail_cons,ih,List.take_succ_cons,val,low,List.headD_cons]

/-- Check that a stored word pair is already reduced. The constructor
for a rational then just packages the signed numerator and denominator. -/
def divisor (n : Nat) (p : Fraction) :=
  euclid n (2*n+1) (p.num.mag.take n) (p.den.take n)

theorem divisor_eq (n : Nat) (p : Fraction) (u : numeral n p.den ≠ 0) :
    numeral n (divisor n p).out =
      Nat.gcd (numeral n p.num.mag) (numeral n p.den) := by
  have e : val (divisor n p).out = Nat.gcd (numeral n p.num.mag) (numeral n p.den) := by
    rw [numeral_take,numeral_take]
    exact euclid_eq (fits_take ..) (fits_take ..) (fits_take ..)
  have h : Fits n (divisor n p).out := by
    unfold Fits
    rw [e]
    exact Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero u) (Nat.gcd_dvd_right ..))
      (numeral_lt ..)
  rw [numeral_eq h,e]
end Mixing

end Orienteering.Binary
