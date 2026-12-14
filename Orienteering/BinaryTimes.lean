import Orienteering.BinaryAdder

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}


/-- Horner multiplication, scanning the bits of the left operand
from the most significant down. Each addition has width 2n. -/
def times (n : Nat) : Nat → Word → Word → Eval Word
  | 0,_,_ => ⟨[],1⟩
  | k+1,x,y =>
    let t := times n k x.tail y
    let p := plus (n+n) (false::t.out) (if low x then y else []) false
    ⟨p.out,t.work+p.work+8⟩

def productCost (n : Nat) := n*(linear (n+n)+8)+1

theorem times_work (n k : Nat) (x y : Word) :
    (times n k x y).work = k*(linear (n+n)+8)+1 := by
  induction k generalizing x with
  | zero => simp [times]
  | succ k ih =>
    simp only [times,ih,plus_work,Nat.succ_mul]
    omega

theorem mul_fits (a : Fits k xs) (b : Fits n ys) : val xs * val ys < 2^(k+n) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt b))
    (Nat.mul_lt_mul_of_pos_right a (Bits.one_le_pow _))

theorem times_eq (a : Fits k xs) (b : Fits n ys) (le : k ≤ n) :
    val (times n k xs ys).out = val xs * val ys := by
  induction k generalizing xs with
  | zero => simp [times,a.base,val]
  | succ k ih =>
    have e := ih a.tail (Nat.le_of_succ_le le)
    have h : Fits (k+n) (times n k xs.tail ys).out := by
      unfold Fits
      rw [e]
      exact mul_fits a.tail b
    have f : Fits (n+n) (if low xs then ys else []) := by
      split
      · exact b.mono (Nat.le_add_left ..)
      · exact Fits.nil _
    have p := (h.cons false).mono (n := n+n) (by omega)
    simp only [times,plus_eq p f,val,e]
    rw [split_val xs, Nat.add_mul, Nat.mul_assoc]
    cases low xs <;> simp [digit,Nat.add_comm,val]

def product (n : Nat) (x y : Word) := times n n x y

theorem product_eq (a : Fits n xs) (b : Fits n ys) :
    val (product n xs ys).out = val xs * val ys := times_eq a b (Nat.le_refl _)

theorem product_fits (a : Fits n xs) (b : Fits n ys) :
    Fits (n+n) (product n xs ys).out := by
  unfold Fits
  rw [product_eq a b]
  exact mul_fits a b

theorem product_work (n : Nat) (x y : Word) : (product n x y).work = productCost n :=
  times_work n n x y

end Orienteering.Binary
