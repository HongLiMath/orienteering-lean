import Orienteering.BitsSize

namespace Orienteering.Bits

variable {x y z : Rat} {b c D k j : Nat}

/-- A common denominator, with a bound on the *unreduced* numerator.
Using this representation through a sequence of additions lets us charge
one bit per addition, even when both summands use earlier results. -/
def Scale (D b : Nat) (x : Rat) :=
  ∃ m : Int, x * D = (m : Rat) ∧ m.natAbs ≤ 2^b

theorem Scale.size (h : Scale D b x) (p : 0 < D) (d : D ≤ 2^b) : Size b x := by
  obtain ⟨m,eq,a⟩ := h
  have f := Size.frac a d
  rw [Rat.mkRat_eq_div,← eq,Rat.mul_div_cancel (by simpa using Nat.ne_of_gt p)] at f
  exact f

theorem Size.scale (h : Size b x) : Scale x.den b x := by
  refine ⟨x.num,?_,h.1⟩
  have e : (x.num : Rat) / x.den = x := by rw [← Rat.mkRat_eq_div,Rat.mkRat_self]
  exact (congrArg (fun r : Rat => r * x.den) e.symm).trans (Rat.div_mul_cancel
    (by simpa using x.den_nz))

theorem Scale.mono (h : Scale D b x) (e : b ≤ c) : Scale D c x := by
  obtain ⟨m,eq,a⟩ := h
  exact ⟨m,eq,Nat.le_trans a (pow_mono e)⟩

theorem Scale.zero (D b : Nat) : Scale D b 0 := ⟨0, Rat.zero_mul _, Nat.zero_le _⟩

theorem Scale.one (d : D ≤ 2^b) : Scale D b 1 := ⟨D, Rat.one_mul _, d⟩

theorem Scale.mul {E : Nat} (h : Scale D b x) (g : Scale E c y) :
    Scale (D*E) (b+c) (x*y) := by
  obtain ⟨m,e,a⟩ := h
  obtain ⟨n,f,t⟩ := g
  refine ⟨m*n,?_,?_⟩
  · rw [Rat.natCast_mul,Rat.intCast_mul,← e,← f]
    grind
  · rw [Int.natAbs_mul]
    exact prod_pow a t

theorem Scale.extend {E : Nat} (h : Scale D b x) (d : E ≤ 2^c) :
    Scale (D*E) (b+c) x := by simpa only [Rat.mul_one] using h.mul (Scale.one d)

theorem Scale.add (h : Scale D b x) (g : Scale D b y) : Scale D (b+1) (x+y) := by
  obtain ⟨m,e,a⟩ := h
  obtain ⟨n,f,t⟩ := g
  refine ⟨m+n,?_,?_⟩
  · rw [Rat.add_mul,e,f,Rat.intCast_add]
  · rw [Nat.pow_succ]
    have := Int.natAbs_add_le m n
    omega

theorem Scale.neg (h : Scale D b x) : Scale D b (-x) := by
  obtain ⟨m,e,a⟩ := h
  exact ⟨-m,by rw [Rat.intCast_neg,← e]; grind,by simpa using a⟩

theorem Scale.sub (h : Scale D b x) (g : Scale D b y) : Scale D (b+1) (x-y) := by
  rw [Rat.sub_eq_add_neg]
  exact h.add g.neg

theorem Scale.halve (h : Scale D b x) : Scale (D*2) b (x/2) := by
  obtain ⟨m,e,a⟩ := h
  refine ⟨m,?_,a⟩
  rw [Rat.natCast_mul, Rat.natCast_ofNat,← e]
  grind

end Orienteering.Bits
