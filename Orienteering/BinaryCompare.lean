import Orienteering.BinaryMultiply

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}
variable {x y : Signed} {a b : Rat}
variable {q r : Fraction}


/-- We allow a signed representation of zero. Its sign alone cannot
be used to decide strict inequalities. -/
def belowZero (n : Nat) (x : Signed) : Eval Bool :=
  let z := minus n [] x.mag false
  ⟨x.neg && z.out.2,z.work+2⟩

theorem belowZero_iff (a : Fits n x.mag) :
    (belowZero n x).out = true ↔ x.int < 0 := by
  have test : (minus n [] x.mag false).out.2 = true ↔ 0 < val x.mag :=
    (minus_eq (Fits.nil n) a).1
  simp only [belowZero,Bool.and_eq_true,test,Signed.int,signed]
  cases x.neg <;> simp <;> omega

def less (n : Nat) (q r : Fraction) : Eval Bool :=
  let d := cross n q (negative r)
  let z := belowZero (n+n+1) d.out
  ⟨z.out,d.work+z.work+4⟩

def lessCost (n : Nat) := crossCost n+(linear (n+n+1)+2)+4

theorem less_work (n : Nat) (q r : Fraction) : (less n q r).work = lessCost n := by
  simp only [less,lessCost,cross_work,belowZero,minus_work]

theorem less_iff (u : Within n q) (v : Within n r)
    (ha : Represents q a) (hb : Represents r b) :
    (less n q r).out = true ↔ a < b := by
  have z := cross_spec u (show Within n (negative r) from v)
  simp only [less]
  rw [belowZero_iff z.2,z.1]
  simp only [negative,flip_int,ha.num,ha.den,hb.num,hb.den,
    Int.neg_mul,Rat.lt_iff]
  omega

def atMost (n : Nat) (q r : Fraction) : Eval Bool :=
  let t := less n r q
  ⟨!t.out,t.work+2⟩

theorem atMost_iff (u : Within n q) (v : Within n r)
    (ha : Represents q a) (hb : Represents r b) :
    (atMost n q r).out = true ↔ a ≤ b := by
  simp only [atMost,Bool.not_eq_true']
  rw [← Bool.not_eq_true,less_iff v u hb ha,Rat.not_lt]

def equal (n : Nat) (q r : Fraction) : Eval Bool :=
  let t := less n r q
  let u := less n q r
  ⟨!(t.out || u.out),t.work+u.work+4⟩

theorem equal_iff (u : Within n q) (v : Within n r)
    (ha : Represents q a) (hb : Represents r b) :
    (equal n q r).out = true ↔ a = b := by
  change (!( (less n r q).out || (less n q r).out )) = true ↔ _
  simp only [Bool.not_eq_true',← Bool.not_eq_true,Bool.or_eq_true,less_iff v u hb ha,
    less_iff u v ha hb,not_or,Rat.not_lt]
  exact ⟨fun p => Rat.le_antisymm p.1 p.2,by rintro rfl; exact ⟨Rat.le_refl,Rat.le_refl⟩⟩

end Orienteering.Binary
