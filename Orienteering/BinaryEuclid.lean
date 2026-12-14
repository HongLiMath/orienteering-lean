import Orienteering.BinaryDivision

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}


/-- The subtraction 0-y borrows exactly when y is nonzero. -/
def euclid (n : Nat) : Nat → Word → Word → Eval Word
  | 0,x,_ => ⟨x,1⟩
  | k+1,x,y =>
    let z := minus n [] y false
    if z.out.2 then
      let u := divMod n x y
      let r := euclid n k y u.out.2
      ⟨r.out,r.work+z.work+u.work+8⟩
    else ⟨x,z.work+4⟩

def gcdStep (n : Nat) := linear n+divisionCost n+8

theorem euclid_work (n k : Nat) (x y : Word) :
    (euclid n k x y).work ≤ k*gcdStep n+1 := by
  induction k generalizing x y with
  | zero => simp [euclid]
  | succ k ih =>
    rw [euclid,Nat.succ_mul]
    split
    · have h := ih y (divMod n x y).out.2
      simp only [minus_work,divMod_work]
      unfold gcdStep at *
      omega
    · simp only [minus_work]
      unfold gcdStep
      omega

theorem euclid_step (b : Fits n ys) (k : Nat) (xs : Word) :
    (euclid n (k+1) xs ys).out =
      if 0 < val ys then (euclid n k ys (divMod n xs ys).out.2).out else xs := by
  have h : (minus n [] ys false).out.2 = true ↔ 0 < val ys := (minus_eq (Fits.nil n) b).1
  rw [euclid]
  split
  next p => rw [if_pos (h.mp p)]
  next p => rw [if_neg (mt h.mpr p)]

theorem halve (h : m ≤ k) (p : 0 < m) : 2*(k%m) ≤ k := by
  by_cases e : 2*m ≤ k
  · have := Nat.mod_lt k p
    omega
  rw [Nat.mod_eq_sub_mod h]
  have := Nat.mod_le (k-m) m
  omega

theorem gcd_step (x y : Nat) : Nat.gcd x y = Nat.gcd y (x%y) := by
  rw [Nat.gcd_comm x y,Nat.gcd_rec y x,Nat.gcd_comm]

/-- Two successive divisions suffice to lose a bit of the second
operand, even if the first pair was initially in increasing order. -/
theorem euclid_eq (a : Fits n xs) (b : Fits n ys) (u : Fits k ys) :
    val (euclid n (2*k+1) xs ys).out = Nat.gcd (val xs) (val ys) := by
  induction k generalizing xs ys with
  | zero =>
    rw [euclid_step b,u.base]
    simp
  | succ k ih =>
    rw [Nat.mul_succ,euclid_step b]
    split
    next p =>
      let r := (divMod n xs ys).out.2
      have eq : val r = val xs % val ys := (divMod_eq a b p).2
      have lt : val r < val ys := eq ▸ Nat.mod_lt _ p
      have f : Fits n r := Nat.lt_trans lt b
      rw [gcd_step,← eq]
      change val (euclid n (2*k+1+1) ys r).out = _
      rw [euclid_step f]
      split
      next pos =>
        let s := (divMod n ys r).out.2
        have e : val s = val ys % val r := (divMod_eq b f pos).2
        have sm : Fits n s := Nat.lt_trans (e ▸ Nat.mod_lt _ pos) f
        have d : Fits k s := by
          have h := halve (Nat.le_of_lt lt) pos
          unfold Fits at *
          rw [Nat.pow_succ] at u
          omega
        rw [gcd_step (val ys),← e]
        exact ih f sm d
      next z =>
        have q : val r = 0 := by omega
        simp [q]
    next z =>
      have q : val ys = 0 := by omega
      simp [q]

end Orienteering.Binary
