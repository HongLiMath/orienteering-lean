import Orienteering.Model

namespace Orienteering.Discount.Carve

variable {D L M : Nat} {f : Nat → Nat}

/- If every shell has more than a 1/D fraction of the current mass,
then each D*L layers increase the mass by a factor of at least L.
This polynomial form is convenient when choosing the sampling radius. -/
theorem advance (pos : 0 < D)
    (step : ∀ i < M, (D+1)*f i < D*f (i+1)) (b : Nat) (h : b+D*L ≤ M) :
    L*f b ≤ f (b+D*L) := by
  have claim : ∀ n, b+n ≤ M → n*f b + D*f b ≤ D*f (b+n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro le
      have hi := ih (by omega)
      have grow := step (b+n) (by omega)
      rw [Nat.add_mul,Nat.one_mul] at grow
      have inc : f b ≤ f (b+n) :=
        Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ _) hi) pos
      rw [Nat.succ_mul,← Nat.add_assoc b]
      omega
  have hh := claim (D*L) h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  omega

def layers (D L : Nat) := 4*(D*L)

theorem thin_layer (pos : 0 < D) (start : 0 < f 0)
    (last : f (layers D L) < L^4) :
    ∃ i < layers D L, D*f (i+1) ≤ (D+1)*f i := by
  apply Classical.byContradiction
  intro bad
  have grow : ∀ i < layers D L, (D+1)*f i < D*f (i+1) :=
    fun i hi => Nat.lt_of_not_le (fun le => bad ⟨i,hi,le⟩)
  have inductionBound : ∀ k ≤ 4, L^k ≤ f (k*(D*L)) := by
    intro k
    induction k with
    | zero => simpa using (show 1 ≤ f 0 from start)
    | succ k ih =>
      intro le
      rw [Nat.pow_succ,Nat.mul_comm (L^k),Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (ih (by omega)))
        (advance pos grow _ (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ le))
  exact Nat.not_le.mpr last (inductionBound 4 (by decide))

end Orienteering.Discount.Carve
