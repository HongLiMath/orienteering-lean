import Orienteering.BinaryTimes

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}


structure Signed where
  neg : Bool
  mag : Word

def signed (s : Bool) (m : Nat) : Int := if s then -(m : Int) else m
def Signed.int (x : Signed) := signed x.neg (val x.mag)

def pos (x : Word) : Signed := ⟨false,x⟩
def flip (x : Signed) : Signed := ⟨!x.neg,x.mag⟩

theorem pos_int (x : Word) : (pos x).int = (val x : Int) := rfl

theorem flip_int (x : Signed) : (flip x).int = -x.int := by
  simp only [Signed.int,signed,flip]
  cases x.neg <;> simp

theorem abs_int (x : Signed) : x.int.natAbs = val x.mag := by
  simp only [Signed.int,signed]
  split <;> simp

def smul (n : Nat) (x y : Signed) : Eval Signed :=
  let t := product n x.mag y.mag
  ⟨⟨xor x.neg y.neg,t.out⟩,t.work+4⟩

variable {x y : Signed}

theorem smul_eq (a : Fits n x.mag) (b : Fits n y.mag) :
    (smul n x y).out.int = x.int * y.int := by
  simp only [smul,Signed.int,signed,product_eq a b,Int.natCast_mul]
  cases x.neg <;> cases y.neg <;> simp [Int.mul_neg,Int.neg_mul]

theorem smul_work (n : Nat) (x y : Signed) :
    (smul n x y).work = productCost n + 4 := by simp only [smul,product_work]

def splus (n : Nat) (x y : Signed) : Eval Signed :=
  let p := plus n x.mag y.mag false
  let u := minus n x.mag y.mag false
  let v := minus n y.mag x.mag false
  let z := if x.neg == y.neg then Signed.mk x.neg p.out
    else if u.out.2 then Signed.mk y.neg v.out.1 else Signed.mk x.neg u.out.1
  ⟨z,p.work+u.work+v.work+8⟩

theorem splus_eq (a : Fits n x.mag) (b : Fits n y.mag) :
    (splus n x y).out.int = x.int + y.int := by
  obtain ⟨cmp,d⟩ := minus_eq a b
  have f := (minus_eq b a).2
  simp only [splus,cmp]
  split
  next same =>
    have same := beq_iff_eq.mp same
    simp only [Signed.int,signed,plus_eq a b,same]
    split <;> omega
  next ne =>
    split
    next lt =>
      simp only [Signed.int,signed,f (Nat.le_of_lt lt)]
      cases h : x.neg <;> cases e : y.neg <;> simp [h,e] at ne ⊢ <;> omega
    next ge =>
      simp only [Signed.int,signed,d (Nat.le_of_not_lt ge)]
      cases h : x.neg <;> cases e : y.neg <;> simp [h,e] at ne ⊢ <;> omega

theorem splus_fits (a : Fits n x.mag) (b : Fits n y.mag) :
    Fits (n+1) (splus n x y).out.mag := by
  unfold Fits
  rw [← abs_int,splus_eq a b,Nat.pow_succ]
  have le := Int.natAbs_add_le x.int y.int
  rw [abs_int,abs_int] at le
  unfold Fits at *
  omega

theorem splus_work (n : Nat) (x y : Signed) :
    (splus n x y).work = 3*linear n + 8 := by
  simp only [splus,plus_work,minus_work]
  omega

end Orienteering.Binary
