import Orienteering.BinaryCompare

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}
variable {x y : Signed} {a b : Rat}
variable {q r : Fraction}


inductive Op where
  | add | sub | mul | div | neg | inv

inductive Rel where
  | lt | le | eq

def Op.rat (a b : Rat) : Op → Rat
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a/b
  | .neg => -a
  | .inv => a⁻¹

def Rel.rat (a b : Rat) : Rel → Prop
  | .lt => a < b
  | .le => a ≤ b
  | .eq => a = b

def Op.run (n : Nat) (q r : Fraction) : Op → Eval Fraction
  | .add => radd n q r
  | .sub => rsub n q r
  | .mul => rmul n q r
  | .div => rdiv n q r
  | .neg => ⟨negative q,2⟩
  | .inv => rinv n q

def Rel.run (n : Nat) (q r : Fraction) : Rel → Eval Bool
  | .lt => less n q r
  | .le => atMost n q r
  | .eq => equal n q r

theorem Op.correct (o : Op) (u : Within n q) (v : Within n r)
    (ha : Represents q a) (hb : Represents r b) :
    Represents (o.run n q r).out (o.rat a b) := by
  cases o
  · exact radd_correct u v ha hb
  · exact rsub_correct u v ha hb
  · exact rmul_correct u v ha hb
  · exact rdiv_correct u v ha hb
  · exact ha.neg
  · exact rinv_correct u ha

theorem Rel.correct (o : Rel) (u : Within n q) (v : Within n r)
    (ha : Represents q a) (hb : Represents r b) :
    (o.run n q r).out = true ↔ o.rat a b := by
  cases o
  · exact less_iff u v ha hb
  · exact atMost_iff u v ha hb
  · exact equal_iff u v ha hb

def cost (n : Nat) := addCost n + mulCost n + linear n + 2*lessCost n + 32

theorem Op.work (o : Op) (n : Nat) (q r : Fraction) : (o.run n q r).work ≤ cost n := by
  have d := rmul_work n q (rinv n r).out
  have m := rmul_work n q r
  have a := radd_work n q r
  have s := radd_work n q (negative r)
  cases o <;> simp only [run,rsub,rdiv,rinv_work,cost] <;> omega

theorem Rel.work (o : Rel) (n : Nat) (q r : Fraction) : (o.run n q r).work ≤ cost n := by
  cases o <;> simp only [run,atMost,equal,less_work,cost] <;> omega

/-- A budget of k bits in the Size convention permits the endpoint
2^k, hence the extra bit in the capacity of a register. -/
theorem step_value (o : Op) (sa : Bits.Size k a) (sb : Bits.Size k b)
    (ha : Represents q a) (hb : Represents r b) :
    Represents (o.run (k+1) q r).out (o.rat a b) ∧
      (o.run (k+1) q r).work ≤ cost (k+1) :=
  ⟨o.correct (ha.fits sa) (hb.fits sb) ha hb,o.work ..⟩

theorem step_test (o : Rel) (sa : Bits.Size k a) (sb : Bits.Size k b)
    (ha : Represents q a) (hb : Represents r b) :
    ((o.run (k+1) q r).out = true ↔ o.rat a b) ∧
      (o.run (k+1) q r).work ≤ cost (k+1) :=
  ⟨o.correct (ha.fits sa) (hb.fits sb) ha hb,o.work ..⟩

end Orienteering.Binary
