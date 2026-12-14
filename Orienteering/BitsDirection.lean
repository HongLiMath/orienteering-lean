import Orienteering.BitsTotals

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

/-- Only integrality and a polynomial bound on the bit length are needed
for the lifted circulation. The recursive lift sums at most n entries at
each of at most n contractions. -/
theorem cycle_bound [DecidableEq V] [DecidableEq E] (h : cycle ends es = some d) :
    ∀ e, Scale 1 (es.length*es.length) (d e) := by
  induction es generalizing ends d with
  | nil => simp [cycle] at h
  | cons a es ih =>
    rw [cycle] at h
    split at h
    · cases h
      intro e
      unfold put
      split
      · exact Scale.one (one_le_pow _)
      · exact Scale.zero ..
    obtain ⟨g,u,rfl⟩ := Option.map_eq_some_iff.mp h
    have b := ih u
    intro e
    rw [List.length_cons,Nat.succ_mul,Nat.mul_succ]
    unfold put
    split
    · exact (total_net ends (ends a).2 (es := es) (w := g) (fun k _ => b k)).mono (by omega)
    · exact (b e).mono (by omega)

theorem direction_bound [DecidableEq V] [DecidableEq E] (h : direction ends es w = some d)
    (sz : es.length ≤ n) : ∀ e, Scale 1 (n*n) (d e) := by
  obtain ⟨g,u,rfl⟩ := Option.map_eq_some_iff.mp h
  have l := Nat.le_trans (List.length_filter_le (openArc w) es) sz
  intro e
  dsimp only
  split
  · exact (cycle_bound u e).mono (Nat.mul_le_mul l l)
  · exact Scale.zero ..

theorem signed_bound {W : Type} [DecidableEq W] [DecidableEq E] {ports : E → W × W}
    (h : direction ports es w = some d) (sz : es.length ≤ n) (ends : E → V × V)
    (f : E → Rat) (bs : List (Block V)) :
    ∀ e, Scale 1 (n*n) (signed ends f es bs w d e) := by
  intro e
  unfold signed
  split
  · exact direction_bound h sz e
  · exact (direction_bound h sz e).neg

end Orienteering.Bits
