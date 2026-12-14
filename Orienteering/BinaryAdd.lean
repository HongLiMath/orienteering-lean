import Orienteering.BinaryFraction

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}
variable {x y : Signed} {a b : Rat}
variable {q r : Fraction}


def negative (q : Fraction) : Fraction := ⟨flip q.num,q.den⟩

theorem Represents.neg (h : Represents q a) : Represents (negative q) (-a) := by
  exact ⟨(flip_int _).trans (congrArg Neg.neg h.num),h.den⟩

def cross (n : Nat) (q r : Fraction) : Eval Signed :=
  let u := smul n q.num (pos r.den)
  let v := smul n r.num (pos q.den)
  let t := splus (n+n) u.out v.out
  ⟨t.out,u.work+v.work+t.work+6⟩

def crossCost (n : Nat) := productCost n + 4 + (productCost n + 4) + (3*linear (n+n)+8) + 6

theorem cross_work (n : Nat) (q r : Fraction) :
    (cross n q r).work = crossCost n := by
  simp only [cross,crossCost,splus_work,smul_work]

theorem cross_spec (u : Within n q) (v : Within n r) :
    (cross n q r).out.int = q.num.int * (val r.den : Int) + r.num.int * (val q.den : Int) ∧
    Fits (n+n+1) (cross n q r).out.mag := by
  have x : Fits (n+n) (smul n q.num (pos r.den)).out.mag := product_fits u.1 v.2
  have y : Fits (n+n) (smul n r.num (pos q.den)).out.mag := product_fits v.1 u.2
  refine ⟨?_,splus_fits x y⟩
  simp only [cross,splus_eq x y,smul_eq u.1 (show Fits n (pos r.den).mag from v.2),
    smul_eq v.1 (show Fits n (pos q.den).mag from u.2),pos_int]

def radd (n : Nat) (q r : Fraction) : Eval Fraction :=
  let u := cross n q r
  let v := product n q.den r.den
  let w := reduce (n+n+1) u.out v.out
  ⟨w.out,u.work+v.work+w.work+8⟩

def addCost (n : Nat) := crossCost n + productCost n + reduceCost (n+n+1) + 8

theorem radd_work (n : Nat) (q r : Fraction) : (radd n q r).work ≤ addCost n := by
  simp only [radd,addCost,cross_work,product_work]
  have := reduce_work (n+n+1) (cross n q r).out (product n q.den r.den).out
  omega

theorem radd_correct (u : Within n q) (v : Within n r)
    (ha : Represents q a) (hb : Represents r b) :
    Represents (radd n q r).out (a+b) := by
  have h := cross_spec u v
  have e := product_eq u.2 v.2
  have f := (product_fits u.2 v.2).mono (Nat.le_succ _)
  have z := reduce_correct h.2 f (by rw [e]; exact Nat.mul_pos ha.pos hb.pos)
  rw [h.1,e,ha.num,hb.num,ha.den,hb.den,← Rat.add_def'] at z
  exact z

def rsub (n : Nat) (q r : Fraction) : Eval Fraction :=
  let d := radd n q (negative r)
  ⟨d.out,d.work+2⟩

theorem rsub_correct (u : Within n q) (v : Within n r)
    (ha : Represents q a) (hb : Represents r b) :
    Represents (rsub n q r).out (a-b) := by
  rw [Rat.sub_eq_add_neg]
  exact radd_correct u v ha hb.neg

end Orienteering.Binary
