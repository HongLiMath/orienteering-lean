import Std

namespace Orienteering.Bits

variable {x y z : Rat} {b c D k j : Nat}

/-- Both integers in the reduced fraction have magnitude at most 2^b. -/
def Size (b : Nat) (x : Rat) := x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

theorem pow_mono (h : b ≤ c) : 2^b ≤ 2^c := Nat.pow_le_pow_right (by decide) h

theorem Size.mono (h : Size b x) (e : b ≤ c) : Size c x :=
  ⟨Nat.le_trans h.1 (pow_mono e), Nat.le_trans h.2 (pow_mono e)⟩

theorem one_le_pow (b : Nat) : 1 ≤ 2^b := pow_mono (Nat.zero_le b)

theorem Size.zero (b : Nat) : Size b 0 := ⟨Nat.zero_le _, one_le_pow b⟩

theorem Size.nat {m : Nat} (h : m ≤ 2^b) : Size b (m : Rat) :=
  ⟨h, one_le_pow b⟩

theorem Size.int {m : Int} (h : m.natAbs ≤ 2^b) : Size b (m : Rat) :=
  ⟨h, one_le_pow b⟩

theorem Size.frac {p : Int} {q : Nat} (hp : p.natAbs ≤ 2^b) (hq : q ≤ 2^b) :
    Size b (mkRat p q) := by
  by_cases h : q = 0
  · rw [Rat.mkRat_def,dif_pos h]
    exact Size.zero b
  rw [← Rat.normalize_eq_mkRat h]
  obtain ⟨m,hm,hn,hd⟩ := Rat.normalize_num_den' p q h
  have t : 1 ≤ m := by omega
  constructor
  · rw [hn, Int.natAbs_mul, Int.natAbs_natCast] at hp
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ t) hp
  · rw [hd] at hq
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ t) hq

theorem prod_pow {p q : Nat} (hp : p ≤ 2^b) (hq : q ≤ 2^c) :
    p*q ≤ 2^(b+c) := by rw [Nat.pow_add]; exact Nat.mul_le_mul hp hq

theorem Size.mul (h : Size b x) (g : Size c y) : Size (b+c) (x*y) := by
  rw [Rat.mul_def']
  apply Size.frac _ (prod_pow h.2 g.2)
  rw [Int.natAbs_mul]
  exact prod_pow h.1 g.1

theorem Size.neg (h : Size b x) : Size b (-x) := by simpa [Size] using h

theorem Size.add (h : Size b x) (g : Size c y) : Size (b+c+1) (x+y) := by
  rw [Rat.add_def']
  apply Size.frac
  · refine Nat.le_trans (Int.natAbs_add_le ..) ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Nat.pow_succ]
    have a := prod_pow h.1 g.2
    have d := prod_pow g.1 h.2
    rw [Nat.add_comm c b] at d
    omega
  · exact Nat.le_trans (prod_pow h.2 g.2) (pow_mono (Nat.le_succ _))

theorem Size.sub (h : Size b x) (g : Size c y) : Size (b+c+1) (x-y) := by
  rw [Rat.sub_eq_add_neg]
  exact h.add g.neg

theorem Size.inv (h : Size b x) : Size b x⁻¹ := by
  unfold Size
  rw [Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_natCast]
  have t : x.num.sign.natAbs ≤ 1 := by
    cases x.num <;> simp [Int.sign] <;> split <;> simp
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul t h.2) (by simp)
  · split
    · exact one_le_pow _
    · exact h.1

theorem Size.div (h : Size b x) (g : Size c y) : Size (b+c) (x/y) := h.mul g.inv

end Orienteering.Bits
