import Orienteering.BinaryAdd

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}
variable {x y : Signed} {a b : Rat}
variable {q r : Fraction}


def rmul (n : Nat) (q r : Fraction) : Eval Fraction :=
  let p := smul n q.num r.num
  let d := product n q.den r.den
  let u := reduce (n+n) p.out d.out
  ⟨u.out,p.work+d.work+u.work+8⟩

def mulCost (n : Nat) := productCost n+4+productCost n+reduceCost (n+n)+8

theorem rmul_work (n : Nat) (q r : Fraction) : (rmul n q r).work ≤ mulCost n := by
  simp only [rmul,mulCost,product_work,smul_work]
  have := reduce_work (n+n) (smul n q.num r.num).out (product n q.den r.den).out
  omega

theorem rmul_correct (u : Within n q) (v : Within n r)
    (ha : Represents q a) (hb : Represents r b) :
    Represents (rmul n q r).out (a*b) := by
  have p : Fits (n+n) (smul n q.num r.num).out.mag := product_fits u.1 v.1
  have e := product_eq u.2 v.2
  have z := reduce_correct p (product_fits u.2 v.2)
    (by rw [e]; exact Nat.mul_pos ha.pos hb.pos)
  rw [smul_eq u.1 v.1,e,ha.num,hb.num,ha.den,hb.den,← Rat.mul_def'] at z
  exact z

def rinv (n : Nat) (q : Fraction) : Eval Fraction :=
  let u := minus n [] q.num.mag false
  let z := if u.out.2 then Fraction.mk ⟨q.num.neg,q.den⟩ q.num.mag
           else Fraction.mk ⟨false,[]⟩ [true]
  ⟨z,u.work+6⟩

theorem rinv_work (n : Nat) (q : Fraction) : (rinv n q).work = linear n+6 := by
  simp only [rinv,minus_work]

theorem sign_mag (t : Bool) (p : 0 < m) (k : Nat) :
    signed t k = (signed t m).sign * (k:Int) := by
  cases t
  · rw [show signed false m = (m:Int) from rfl,Int.sign_eq_one_of_pos (by omega),Int.one_mul]
    rfl
  · rw [show signed true m = -(m:Int) from rfl,Int.sign_eq_neg_one_of_neg (by omega),Int.neg_one_mul]
    rfl

theorem rinv_correct (u : Within n q) (ha : Represents q a) :
    Represents (rinv n q).out a⁻¹ := by
  have test : (minus n [] q.num.mag false).out.2 = true ↔ 0 < val q.num.mag :=
    (minus_eq (Fits.nil n) u.1).1
  have eq := abs_int q.num
  rw [ha.num] at eq
  simp only [rinv,test]
  split
  next pos =>
    have ne : a.num ≠ 0 := by omega
    constructor
    · rw [Rat.num_inv,← ha.num,← ha.den]
      exact sign_mag q.num.neg pos _
    · rw [Rat.den_inv,if_neg ne,eq]
  next z =>
    have e : a.num = 0 := by omega
    constructor
    · rw [Rat.num_inv,e]
      simp [Signed.int,signed,val]
    · rw [Rat.den_inv,e,if_pos rfl]
      rfl

def rdiv (n : Nat) (q r : Fraction) : Eval Fraction :=
  let p := rinv n r
  let z := rmul n q p.out
  ⟨z.out,p.work+z.work+2⟩

theorem rdiv_correct (u : Within n q) (v : Within n r)
    (ha : Represents q a) (hb : Represents r b) :
    Represents (rdiv n q r).out (a/b) := by
  have inv := rinv_correct v hb
  have w : Within n (rinv n r).out := by
    simp only [rinv]
    split
    · exact ⟨v.2,v.1⟩
    · have z := hb.pos
      have l := v.2
      exact ⟨Fits.nil n,show 1 < 2^n from Nat.lt_of_le_of_lt z l⟩
  exact rmul_correct u w ha inv

end Orienteering.Binary
