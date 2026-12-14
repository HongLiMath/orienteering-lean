import Orienteering.RoutedPiece

/-! Common scale for the calls generating strip candidates. The number
of budgets is polynomial even when R is very small. -/
namespace Orienteering.Strip
open Grid Program DP
variable {V : Type} (I : Instance V) [DecidableEq V]

def cap (m : Nat) := 1536 * m * m

omit [DecidableEq V] in
theorem capacity (R : Rat) :
    (cap (size I) : Rat) * unit I R = (size I : Rat) * (12*R) := by
  rw [cap,Rat.natCast_mul,Rat.natCast_mul]
  conv => rhs; rw [← unit_eq I R]
  grind

omit [DecidableEq V] in
theorem allowance {R : Rat} (pos : 0 ≤ R) :
    R/4 + (size I : Rat)*unit I R ≤ R/2 := by
  have quarter : 4*(R/4) = R := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
  have half : 2*(R/2) = R := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
  have eq : 128*((size I : Rat)*unit I R) = R := by rw [← Rat.mul_assoc]; exact unit_eq I R
  grind

/-- A sufficient local guarantee. Only the sum of the length of p and
the cost of a feasible comparison transport is bounded. -/
def Serves (P : Pool V) : Prop :=
  ∀ a b R, 0 < R → ∀ i j vs, Ends (loc a b i) (loc a b j) vs →
    vs.Nodup → Limited I a R vs → Small I a R vs →
    past I a i ⊆ past I a j → Inside I a i j vs →
    ∃ p ∈ P a b R i j, Inside I a i j (route (loc a b i) (loc a b j) p) ∧
      value I vs ≤ reward I (loc a b i) (loc a b j) p ∧
      ∃ w save, Plan I a R (loc a b i) (loc a b j) vs w save ∧
      length I (loc a b i) (loc a b j) p + Transport.volume I w.flow ≤
        2 * along I.d vs + unit I R

theorem same_visits {vs ws : List V} (same : ∀ z, z ∈ vs ↔ z ∈ ws) :
    value I vs = value I ws := by
  have := value_mono (I := I) (xs := vs) (ys := ws) (fun z => (same z).mp)
  have := value_mono (I := I) (xs := ws) (ys := vs) (fun z => (same z).mpr)
  grind

omit [DecidableEq V] in
theorem allowed {a : V} {i j : State V} {vs ws : List V}
    (h : Inside I a i j vs) (same : ∀ z, z ∈ ws ↔ z ∈ vs) : Inside I a i j ws :=
  fun z m => h z ((same z).mp m)

theorem budget_index {a : V} {R : Rat} {vs : List V} (pos : 0 < R)
    (nd : vs.Nodup) (lim : Limited I a R vs) (sm : Small I a R vs) :
    ∃ k ∈ List.range (cap (size I)+1), along I.d vs ≤ (k : Rat) * unit I R ∧
      (k : Rat) * unit I R ≤ along I.d vs + unit I R := by
  have nn : 0 ≤ R := by grind
  have sz : vs.length ≤ size I := Nat.le_succ_of_le
    (nodup_bound _ _ nd (fun _ _ => I.complete _))
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr sz)
    (show 0 ≤ 12*R by grind)
  have high := Rat.le_trans (small_bound nn lim sm).2 le
  rw [← capacity] at high
  have low : 0 ≤ along I.d vs := by
    clear high le sz nd sm lim
    induction vs with
    | nil => exact Rat.le_refl
    | cons x xs ih =>
      cases xs with
      | nil => exact Rat.le_refl
      | cons y ys =>
        rw [along]
        have := I.nonneg x y
        grind
  obtain ⟨l,r,_,k⟩ := up_spec (unit_pos I nn) low _ high
  exact ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le k),l,r⟩

end Orienteering.Strip
