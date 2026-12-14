import Orienteering.BitsLimits
import Orienteering.RoundingRun

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

variable {z z' : Discount.State V E} {I : Instance V}

def stepBits (n : Nat) := n*n+n+3

/-- No product of two old denominators occurs. The factor selected by
the step length is used once for the entire new vector. -/
theorem pivot_bound {W : Type} [DecidableEq W] [DecidableEq E] {ports : E → W × W}
    (dp : 0 < D) (ds : D ≤ 2^b) (h : ∀ e ∈ es, Scale D b (w e)) (sz : es.length ≤ n)
    (dir : direction ports es w = some d) (ends : E → V × V) (f : E → Rat)
    (bs : List (Block V)) :
    ∃ Q : Nat, 0 < Q ∧ Q ≤ 2^(b+stepBits n) ∧
      ∀ e ∈ es, Scale Q (b+stepBits n) (pivot ends f es bs w d e) := by
  obtain ⟨M,mp,ms,ratio⟩ := pivot_ratio ds h sz dir ends f bs
  refine ⟨D*M,Nat.mul_pos dp mp,Nat.le_trans (prod_pow ds ms)
    (pow_mono (by unfold stepBits; omega)),?_⟩
  intro e mem
  have old := (h e mem).extend ms
  have shift := ratio.mul_int (signed_bound dir sz ends f bs e)
  exact ((old.mono (by omega)).add shift).mono (by unfold stepBits; omega)

structure Weights (n b : Nat) (z : Discount.State V E) : Prop where
  size : z.es.length ≤ n
  scaled : ∃ D : Nat, 0 < D ∧ D ≤ 2^b ∧ ∀ e ∈ z.es, Scale D b (z.w e)

theorem Weights.mono (h : Weights n b z) (l : b ≤ c) : Weights n c z := by
  obtain ⟨D,p,d,a⟩ := h.scaled
  exact ⟨h.size,D,p,Nat.le_trans d (pow_mono l),fun e m => (a e m).mono l⟩

theorem Weights.arc (h : Weights n b z) (e : E) (m : e ∈ z.es) : Size b (z.w e) := by
  obtain ⟨D,p,d,a⟩ := h.scaled
  exact (a e m).size p d

theorem Weights.mass (h : Weights n b z) (ends : E → V × V) (q : Block V) :
    Size (b+n) (Discount.mass ends z.es z.w q) := by
  obtain ⟨D,p,d,a⟩ := h.scaled
  exact ((total_mass ends q a).mono (Nat.add_le_add_left h.size b)).size p
    (Nat.le_trans d (pow_mono (Nat.le_add_right ..)))

theorem Weights.shrink [DecidableEq V] (h : Weights n b z)
    (I : Instance V) (ends : E → V × V) (q : Block V) :
    Weights n b (Discount.State.shrink I ends z q) := by
  obtain ⟨D,p,d,a⟩ := h.scaled
  exact ⟨Nat.le_trans (List.length_filter_le _ _) h.size,D,p,d,
    fun e m => a e (List.mem_filter.mp m).1⟩

theorem Weights.next [DecidableEq V] [DecidableEq E] (h : Weights n b z)
    (go : Discount.State.next I ends f z = some z') : Weights n (b+stepBits n) z' := by
  unfold Discount.State.next at go
  split at go
  · cases go
    exact (h.shrink ..).mono (Nat.le_add_right ..)
  obtain ⟨v,dir,rfl⟩ := Option.map_eq_some_iff.mp go
  obtain ⟨D,p,d,a⟩ := h.scaled
  refine ⟨h.size,?_⟩
  simp only [Discount.State.move,cache_eq]
  exact pivot_bound p d a h.size dir ends f z.bs

end Orienteering.Bits
