import Orienteering.BinaryAdder

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}


/-- Extend the remainder by the next bit. A failed subtraction leaves
it in place and emits a zero bit into the quotient. -/
def divide (n : Nat) : Nat → Word → Word → Eval (Word × Word)
  | 0,_,_ => ⟨([],[]),1⟩
  | k+1,x,y =>
    let t := divide n k x.tail y
    let r := low x :: t.out.2
    let z := minus (n+1) r y false
    let qr := if z.out.2 then (false :: t.out.1,r) else (true :: t.out.1,z.out.1)
    ⟨qr,t.work+z.work+12⟩

theorem divide_work (n k : Nat) (x y : Word) :
    (divide n k x y).work = k*(linear (n+1)+12)+1 := by
  induction k generalizing x with
  | zero => simp [divide]
  | succ k ih =>
    simp only [divide,ih,minus_work,Nat.succ_mul]
    omega

def QuotRem (x y : Word) (z : Word × Word) :=
  val x = val z.1 * val y + val z.2 ∧ val z.2 < val y

theorem divide_correct (a : Fits k xs) (b : Fits n ys) (p : 0 < val ys) :
    QuotRem xs ys (divide n k xs ys).out := by
  induction k generalizing xs with
  | zero => simp [QuotRem,divide,val,p,a.base]
  | succ k ih =>
    let qr := (divide n k xs.tail ys).out
    let r := low xs :: qr.2
    let z := (minus (n+1) r ys false).out
    have inv : QuotRem xs.tail ys qr := ih a.tail
    have fit : Fits n qr.2 := Nat.lt_trans inv.2 b
    have test : (z.2 = true ↔ val r < val ys) ∧
        (val ys ≤ val r → val z.1 = val r - val ys) :=
      minus_eq (fit.cons _) (b.mono (Nat.le_succ _))
    have step : val xs = 2*(val qr.1*val ys)+val r := by
      rw [split_val xs,inv.1]
      unfold r
      rw [val]
      omega
    have lt : val r < 2*val ys := by
      unfold r
      rw [val]
      have := digit_le (low xs)
      have := inv.2
      omega
    change QuotRem xs ys (if z.2 then (false::qr.1,r) else (true::qr.1,z.1))
    split
    next lo =>
      refine ⟨?_,test.1.mp lo⟩
      simp only [val,digit,Bool.false_eq_true,if_false,Nat.zero_add,Nat.mul_assoc]
      exact step
    next hi =>
      have ge := Nat.le_of_not_lt (mt test.1.mpr hi)
      simp only [QuotRem,val,digit,if_true,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,
        test.2 ge]
      omega

def divMod (n : Nat) (x y : Word) := divide n n x y
def divisionCost (n : Nat) := n*(linear (n+1)+12)+1

theorem divMod_work (n : Nat) (x y : Word) : (divMod n x y).work = divisionCost n :=
  divide_work n n x y

theorem divMod_eq (a : Fits n xs) (b : Fits n ys) (p : 0 < val ys) :
    val (divMod n xs ys).out.1 = val xs / val ys ∧
    val (divMod n xs ys).out.2 = val xs % val ys := by
  obtain ⟨h,lt⟩ : QuotRem xs ys (divMod n xs ys).out := divide_correct a b p
  rw [h,Nat.mul_comm _ (val ys)]
  rw [Nat.mul_add_div p,Nat.div_eq_of_lt lt,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
  exact ⟨rfl,rfl⟩

end Orienteering.Binary
