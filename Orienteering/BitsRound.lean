import Orienteering.BitsPivot
import Orienteering.RecoveryInteger

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

variable {z z' : Discount.State V E} {I : Instance V}

theorem Weights.run [DecidableEq V] [DecidableEq E] (h : Weights n b z)
    (I : Instance V) (ends : E → V × V) (f : E → Rat) (k : Nat) :
    Weights n (b+k*stepBits n) (Discount.State.run I ends f z k) := by
  induction k generalizing z b with
  | zero => simpa [Discount.State.run] using h
  | succ k ih =>
    rw [Discount.State.run,Nat.succ_mul]
    split
    · exact h.mono (by omega)
    next u go => exact (ih (h.next go)).mono (by omega)

def roundingBits (n b : Nat) := b + (2*(n+n)+1)*stepBits n

theorem uniform_weights (x : Rat) (a : Size b x) (sz : es.length ≤ n) (bs : List (Block V)) :
    Weights n b (⟨es,bs,[],fun _ => x⟩ : Discount.State V E) :=
  ⟨sz,x.den,Nat.pos_of_ne_zero x.den_nz,a.2,fun _ _ => a.scale⟩

/-- Covers every prefix of the actual process called by roundFlow. -/
theorem process_weights [DecidableEq V] [DecidableEq E] (I : Instance V)
    (ends : E → V × V) (f : E → Rat) (j m : Nat)
    (sz : es.length ≤ n) (small : bs.length ≤ n) (a : Size b x)
    (le : k ≤ 2*(bs.length+es.length)+1) :
    Weights n (roundingBits n b) (Recovery.Rounding.process m j I ends f
      ⟨es,bs,[],fun _ => x⟩ k).out := by
  rw [Recovery.Rounding.process_eq]
  exact ((uniform_weights x a sz bs).run I ends f k).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) b)

theorem amount_size (m : Nat) : Size m (amount m) :=
  (Size.one 0).div (Size.index (Nat.le_refl m)) |>.mono (by omega)

theorem rounding_prefix [DecidableEq V] [DecidableEq E] (I : Instance V)
    (ends : E → V × V) (f : E → Rat) (j m T : Nat)
    (sz : es.length ≤ n) (small : bs.length ≤ n)
    (le : k ≤ 2*(bs.length+es.length)+1) :
    let z := (Recovery.Rounding.process m j I ends f
      ⟨es,bs,[],fun _ => amount T⟩ k).out
    (∀ e ∈ z.es, Size (roundingBits n T) (z.w e)) ∧
    (∀ q, Size (roundingBits n T+n) (mass ends z.es z.w q)) := by
  have h := process_weights I ends f j m sz small (amount_size T) le
  exact ⟨h.arc,h.mass ends⟩

end Orienteering.Bits
