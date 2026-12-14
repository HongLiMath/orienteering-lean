import Orienteering.BinaryRounding

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}


def tick (k n : Nat) (x : Fraction) :=
  let d := timesIndex k n (input k 128)
  let r := rdiv (k+1) x d.out
  (⟨r.out,d.work+r.work+8*(k+1)⟩ : Eval _)

def tickCost (k : Nat) := scaleCost k + cost (k+1) + 8*(k+1)

theorem tick_work (k n : Nat) (x : Fraction) : (tick k n x).work ≤ tickCost k :=
  Nat.add_le_add_right (Nat.add_le_add (timesIndex_work k n (input k 128))
    (Op.work .div (k+1) x (timesIndex k n (input k 128)).out)) _

theorem tick_holds (h : Holds b p x) (l : tickBits n b ≤ k) :
    Holds (tickBits n b) (tick k n p).out (Program.tick n x) := by
  have num : Size 7 128 := Size.nat (m := 128) (by decide)
  unfold tickBits at l
  have a := Holds.of_input (num.mono (by omega : 7 ≤ k))
  have f : Holds 7 (input k 128) 128 := ⟨a.rep,num⟩
  have d := timesIndex_holds f (Nat.le_refl n) (by omega : n+7 ≤ k)
  rw [Rat.mul_comm] at d
  have g : Holds (7+n) (timesIndex k n (input k 128)).out (128*(n:Rat)) :=
    ⟨d.rep,num.mul (Size.index (Nat.le_refl n))⟩
  simp only [tick,Program.tick]
  exact h.div g l

def limit (k n : Nat) (step : Fraction) := timesIndex k (Program.columns n) step

theorem limit_holds (h : Holds b p x) (l : Program.columns n + tickBits n b ≤ k) :
    Holds k (limit k n (tick k n p).out).out (Program.limit n x) :=
  timesIndex_holds (tick_holds h (Nat.le_trans (Nat.le_add_left ..) l))
    (Nat.le_refl _) l

end Orienteering.Binary
