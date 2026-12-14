import Orienteering.BitsScale

namespace Orienteering.Bits

variable {x y z : Rat} {b c D k j : Nat}

/-- After k levels of the growth computation the common denominator
has acquired at most k factors of two. The second bit per level pays
for an addition or subtraction. -/
def Dyad (D b k : Nat) (x : Rat) := Scale (D * 2^k) (b + 2*k) x

theorem Dyad.base (a : Scale D b x) : Dyad D b 0 x := by simpa [Dyad] using a

theorem Dyad.zero (D b k : Nat) : Dyad D b k 0 := Scale.zero ..

theorem Dyad.size (h : Dyad D b k x) (p : 0 < D) (d : D ≤ 2^b) :
    Size (b + 2*k) x :=
  Scale.size h (Nat.mul_pos p (Nat.pow_pos (by decide)))
    (Nat.le_trans (prod_pow d (Nat.le_refl (2^k))) (pow_mono (by omega)))

theorem Dyad.align (h : Scale (D * 2^k) (b+2*k+1) x) :
    Dyad D b (k+1) x := by
  unfold Dyad
  rw [Nat.pow_succ,← Nat.mul_assoc]
  exact (h.extend (c := 1) (E := 2) (by decide)).mono (by omega)

theorem Dyad.next (h : Dyad D b k x) : Dyad D b (k+1) x :=
  Dyad.align (Scale.mono h (Nat.le_succ _))

theorem Dyad.mono (h : Dyad D b k x) (a : k ≤ j) : Dyad D b j x := by
  induction a with
  | refl => exact h
  | step _ ih => exact ih.next

theorem Dyad.add (h : Dyad D b k x) (g : Dyad D b k y) : Dyad D b (k+1) (x+y) :=
  Dyad.align (Scale.add h g)

theorem Dyad.sub (h : Dyad D b k x) (g : Dyad D b k y) : Dyad D b (k+1) (x-y) :=
  Dyad.align (Scale.sub h g)

theorem Dyad.halve (h : Dyad D b k x) : Dyad D b (k+1) (x/2) := by
  unfold Dyad
  rw [Nat.pow_succ,← Nat.mul_assoc]
  exact (Scale.halve h).mono (by omega)

end Orienteering.Bits
