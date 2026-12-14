import Orienteering.BinaryValue

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}


def unaryCost (k : Nat) := 12*(k+1)*(k+1)

def timesIndex (k m : Nat) (u : Fraction) :=
  let t := rmul (k+1) (input k m) u
  (⟨t.out,t.work+unaryCost k⟩ : Eval _)

def scaleCost (k : Nat) := mulCost (k+1)+unaryCost k

theorem timesIndex_work (k m : Nat) (u : Fraction) :
    (timesIndex k m u).work ≤ scaleCost k :=
  Nat.add_le_add_right (rmul_work _ _ _) _

theorem timesIndex_holds (h : Holds j q u) (a : m ≤ n) (l : n+j ≤ k) :
    Holds k (timesIndex k m q).out ((m:Rat)*u) := by
  have v := (Size.index a).mono (by omega : n ≤ k)
  have f := Holds.of_input v
  have g := h.mono (by omega : j ≤ k)
  have e : Represents (rmul (k+1) (input k (m:Rat)) q).out ((m:Rat)*u) :=
    rmul_correct f.fits g.fits f.rep g.rep
  simp only [timesIndex]
  exact ⟨e,((Size.index a).mul h.size).mono l⟩

def roundUp (k : Nat) (v u : Fraction) : Nat → Eval Nat
  | 0 => ⟨0,1⟩
  | m+1 =>
    let t := timesIndex k m u
    let z := atMost (k+1) v t.out
    if z.out then
      let w := roundUp k v u m
      ⟨w.out,t.work+z.work+w.work+6⟩
    else ⟨m+1,t.work+z.work+6⟩

def roundRate (k : Nat) := scaleCost k+lessCost (k+1)+8

theorem roundUp_work (k : Nat) (v u : Fraction) (m : Nat) :
    (roundUp k v u m).work ≤ m*roundRate k+1 := by
  induction m with
  | zero => simp [roundUp]
  | succ m ih =>
    have z := timesIndex_work k m u
    rw [roundUp,Nat.succ_mul m]
    unfold roundRate at *
    split <;> simp only [atMost,less_work] <;> omega

/-- Correct for all signs, including a zero scale, since the program
may try guesses for which the graph will never be used. -/
theorem roundUp_eq (v : Holds k p x) (s : Holds j q u) (l : m+j ≤ k) :
    (roundUp k p q m).out = Grid.up u x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e := v.le (timesIndex_holds s (Nat.le_succ m) l)
    simp only [roundUp,Grid.up,e,ih (by omega)]
    split <;> rfl

end Orienteering.Binary
