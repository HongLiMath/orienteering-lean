import Orienteering.BitsSize

namespace Orienteering.Binary


/-- Binary words, least significant bit first. Extra zero bits at the
high end are allowed. The represented natural is used in proofs only. -/
abbrev Word := List Bool

def digit (x : Bool) := if x then 1 else 0

def val : Word → Nat
  | [] => 0
  | x :: xs => digit x + 2*val xs

def low (xs : Word) := xs.headD false

theorem digit_le (x : Bool) : digit x ≤ 1 := by cases x <;> decide

theorem split_val (xs : Word) : val xs = digit (low xs) + 2*val xs.tail := by
  cases xs <;> rfl

theorem val_lt (xs : Word) : val xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.length_cons,Nat.pow_succ,val]
    have h := digit_le x
    omega

def Fits (k : Nat) (xs : Word) := val xs < 2^k

variable {k n m : Nat} {xs ys : Word}

theorem Fits.mono (a : Fits k xs) (h : k ≤ n) : Fits n xs :=
  Nat.lt_of_lt_of_le a (Bits.pow_mono h)

theorem Fits.nil (k : Nat) : Fits k [] := Bits.one_le_pow k

theorem Fits.base (a : Fits 0 xs) : val xs = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a)

theorem Fits.tail (a : Fits (k+1) xs) : Fits k xs.tail := by
  unfold Fits at *
  rw [Nat.pow_succ] at a
  have := split_val xs
  omega

theorem Fits.cons (a : Fits k xs) (x : Bool) : Fits (k+1) (x::xs) := by
  unfold Fits at *
  rw [val,Nat.pow_succ]
  have := digit_le x
  omega

/-- Input convention. The arithmetic algorithms below only use
operations on bits and the head and tail of words. -/
def encode : Nat → Nat → Word
  | 0,_ => []
  | n+1,x => decide (x%2 = 1) :: encode n (x/2)

theorem encode_val (h : m < 2^k) : val (encode k m) = m := by
  induction k generalizing m with
  | zero => simp only [Nat.pow_zero] at h; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [encode,val,ih (by omega)]
    simp only [digit,decide_eq_true_eq]
    split <;> omega

/-- Work counts fixed blocks of bit operations, list constructors
and projections. Loop bounds are counters in unary. -/
structure Eval (X : Type) where
  out : X
  work : Nat

def carry (x y c : Bool) :=
  let t := digit x + digit y + digit c
  (decide (t%2 = 1),decide (2 ≤ t))

theorem carry_spec (x y c : Bool) :
    digit (carry x y c).1 + 2*digit (carry x y c).2 = digit x + digit y + digit c := by
  cases x <;> cases y <;> cases c <;> decide

def borrow (x y c : Bool) :=
  let t := 2 + digit x - digit y - digit c
  (decide (t%2 = 1),decide (t < 2))

theorem borrow_spec (x y c : Bool) :
    digit (borrow x y c).1 + digit y + digit c = digit x + 2*digit (borrow x y c).2 := by
  cases x <;> cases y <;> cases c <;> decide

end Orienteering.Binary
