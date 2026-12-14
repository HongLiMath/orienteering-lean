import Orienteering.RecoveryCache

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth.Meter Poly
variable {V E : Type} [DecidableEq V] [DecidableEq E] {I : Instance V}
  {es : List E} {ends : E → V × V} {w f : E → Rat} {z : Discount.State V E}
  {n m k h j a : Nat}

def process (n j : Nat) (I : Instance V) (ends : E → V × V) (f : E → Rat)
    (z : Discount.State V E) : Nat → Result (Discount.State V E)
  | 0 => ⟨z,1⟩
  | k+1 =>
    let p := advanceOne n j I ends f z
    match p.out with
    | none => ⟨z,p.work+4⟩
    | some z' =>
      let t := process n j I ends f z' k
      ⟨t.out,p.work+4+t.work⟩

theorem process_eq (n j : Nat) (I : Instance V) (ends : E → V × V) (f : E → Rat)
    (z : Discount.State V E) (k : Nat) :
    (process n j I ends f z k).out = Discount.State.run I ends f z k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [process,advance_eq,Discount.State.run,ih]
    cases Discount.State.next I ends f z <;> rfl

theorem process_le (I : Instance V) (ends : E → V × V) (f : E → Rat)
    (h : Size n k z) (j : Nat) :
    let p := process n j I ends f z k
    Size n 0 p.out ∧ p.work ≤ k*(stepCost n j+4)+1 := by
  induction k generalizing z with
  | zero => exact ⟨h,by simp [process]⟩
  | succ k ih =>
    have fee := advance_le I ends f h.blocks h.keys j
    rw [process,Nat.succ_mul k (stepCost n j+4)]
    simp only [advance_eq]
    cases e : Discount.State.next I ends f z with
    | none =>
      exact ⟨⟨h.keys,h.blocks,by have := h.remaining; dsimp only; omega,h.stored⟩,
        by dsimp only; omega⟩
    | some p =>
      obtain ⟨size,cost⟩ := ih (h.step e)
      exact ⟨size,by dsimp only; omega⟩

end Orienteering.Discount.Recovery.Rounding
