import Orienteering.BinarySigned
import Orienteering.BinaryEuclid

namespace Orienteering.Binary

variable {k n m j : Nat} {xs ys zs : Word}
variable {x y : Signed} {a b : Rat}


structure Fraction where
  num : Signed
  den : Word

/-- Both the signed numerator and the positive denominator are
represented exactly. In particular the output must be reduced. -/
structure Represents (z : Fraction) (a : Rat) : Prop where
  num : z.num.int = a.num
  den : val z.den = a.den

def Within (k : Nat) (z : Fraction) := Fits k z.num.mag ∧ Fits k z.den

variable {q r : Fraction}

theorem Represents.fits (h : Represents q a) (s : Bits.Size k a) : Within (k+1) q := by
  unfold Within Fits
  rw [← abs_int,h.num,h.den,Nat.pow_succ]
  have := Bits.one_le_pow k
  obtain ⟨u,w⟩ := s
  omega

theorem Represents.pos (h : Represents q a) : 0 < val q.den := by
  rw [h.den]
  exact Nat.pos_of_ne_zero a.den_nz

def input (k : Nat) (a : Rat) : Fraction :=
  ⟨⟨decide (a.num < 0),encode (k+1) a.num.natAbs⟩,encode (k+1) a.den⟩

theorem input_correct (s : Bits.Size k a) : Represents (input k a) a := by
  have h := Bits.one_le_pow k
  obtain ⟨u,v⟩ := s
  constructor
  · simp only [input,Signed.int,signed,decide_eq_true_eq,
      encode_val (m := a.num.natAbs) (k := k+1) (by rw [Nat.pow_succ]; omega)]
    split <;> omega
  · exact encode_val (by rw [Nat.pow_succ]; omega)

def reduce (n : Nat) (x : Signed) (d : Word) : Eval Fraction :=
  let g := euclid n (2*n+1) x.mag d
  let p := divMod n x.mag g.out
  let q := divMod n d g.out
  ⟨⟨⟨x.neg,p.out.1⟩,q.out.1⟩,g.work+p.work+q.work+12⟩

def reduceCost (n : Nat) := (2*n+1)*gcdStep n+1+divisionCost n+divisionCost n+12

theorem reduce_work (n : Nat) (x : Signed) (d : Word) :
    (reduce n x d).work ≤ reduceCost n := by
  simp only [reduce,reduceCost,divMod_work]
  have := euclid_work n (2*n+1) x.mag d
  omega

theorem signed_div (s : Bool) (d : m ∣ k) :
    signed s (k/m) = signed s k / (m:Int) := by
  cases s
  · exact Int.natCast_ediv _ _
  · simp only [signed,if_true,Int.neg_ediv_of_dvd (Int.ofNat_dvd.mpr d),Int.natCast_ediv]

theorem reduce_correct (w : Fits n x.mag) (d : Fits n ys) (p : 0 < val ys) :
    Represents (reduce n x ys).out (mkRat x.int (val ys)) := by
  let g := (euclid n (2*n+1) x.mag ys).out
  have eq : val g = Nat.gcd (val x.mag) (val ys) := euclid_eq w d d
  have nz : 0 < val g := by rw [eq]; exact Nat.gcd_pos_of_pos_right _ p
  have fit : Fits n g := by
    rw [Fits,eq]
    exact Nat.lt_of_le_of_lt (Nat.le_of_dvd p (Nat.gcd_dvd_right ..)) d
  have u := (divMod_eq w fit nz).1
  have v := (divMod_eq d fit nz).1
  rw [Rat.mkRat_def,dif_neg (Nat.ne_of_gt p)]
  constructor
  · change signed x.neg (val (divMod n x.mag g).out.1) = _
    rw [u,eq,Rat.num_normalize,abs_int]
    exact signed_div _ (Nat.gcd_dvd_left ..)
  · change val (divMod n ys g).out.1 = _
    rw [v,eq,Rat.den_normalize,abs_int]

end Orienteering.Binary
