import Orienteering.Incident
import Orienteering.Knapsack

/-! The knapsack budget is measured in units of R/(128 n²).
There is one quantization per selected vertex, independent of order. -/
namespace Orienteering.Incident
open Grid Strip Knapsack
variable {V : Type} (I : Instance V) [DecidableEq V]

omit [DecidableEq V] in
theorem cheapest_nonneg (f : V → Rat) {b : Rat} (base : 0 ≤ b)
    (nn : ∀ z, 0 ≤ f z) (vs : List V) : 0 ≤ cheapest f b vs := by
  induction vs with
  | nil => exact base
  | cons v vs ih =>
    rw [cheapest,cheaper]
    split
    · exact nn _
    exact ih

theorem nonneg (x y : V) {R : Rat} (pos : 0 ≤ R) (v : V) :
    0 ≤ price I x y R v := by
  have base : 0 ≤ 12*R := by grind
  rw [price]
  split
  · split
    · exact Rat.le_refl
    exact cheapest_nonneg _ base (I.nonneg v) _
  unfold two
  apply cheapest_nonneg _ (by grind)
  intro u
  have := cheapest_nonneg _ base (I.nonneg v) ((I.vertices.erase v).erase u)
  have := I.nonneg v u
  grind

theorem up_le {p μ : Rat} (low : 0 ≤ p) (step : 0 ≤ μ) (k : Nat) :
    up μ p k ≤ k ∧ (up μ p k : Rat)*μ ≤ p + μ := by
  induction k with
  | zero => simp only [up]; exact ⟨Nat.le_refl _,by grind⟩
  | succ k ih =>
    rw [up]
    split
    · exact ⟨Nat.le_succ_of_le ih.1,ih.2⟩
    · rw [Rat.natCast_add,Rat.add_mul]
      exact ⟨Nat.le_refl _,by grind⟩

def ticket (x y : V) (R : Rat) (v : V) :=
  up (Prefix.quantum I R) (price I x y R v) (2*cap (size I))

def charge (x y : V) (R : Rat) (q : List V) :=
  (cost (ticket I x y R) q : Rat) * Prefix.quantum I R

def mandatory (x y : V) (v : V) := decide (v = x ∨ v = y)
def rows (x y : V) (R : Rat) (A : List V) :=
  table I (ticket I x y R) (mandatory x y) A

theorem ticket_le (x y : V) (R : Rat) (v : V) : ticket I x y R v ≤ 2*cap (size I) := by
  unfold ticket
  generalize 2*cap (size I) = k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [up]; split <;> omega

theorem charge_le (x y : V) {R : Rat} (pos : 0 ≤ R) (vs : List V) :
    charge I x y R vs ≤ DP.total (price I x y R) vs + (vs.length : Rat)*Prefix.quantum I R := by
  induction vs with
  | nil => simp only [charge,cost,List.map_nil,List.sum_nil,DP.total,List.length_nil]; grind
  | cons v vs ih =>
    have le : (ticket I x y R v : Rat)*Prefix.quantum I R ≤ price I x y R v + Prefix.quantum I R :=
      (up_le (nonneg I x y pos v) (Prefix.quantum_nonneg I pos) _).2
    unfold charge cost at *
    simp only [List.map_cons,List.sum_cons,DP.total,List.length_cons,Rat.natCast_add,
      Rat.add_mul]
    grind

theorem upper {x y : V} {R : Rat} {vs A : List V} (pos : 0 ≤ R)
    (nd : A.Nodup) (e : Ends x y vs) (simple : vs.Nodup) (avail : vs ⊆ A) :
    ∃ q ∈ rows I x y R A, value I vs ≤ value I q ∧
      charge I x y R q ≤ 2*along I.d vs + unit I R := by
  have keep : ∀ z ∈ A, mandatory x y z = true → z ∈ vs := by
    intro z _ h
    rcases of_decide_eq_true h with rfl|rfl
    · exact (endpoints e).1
    exact (endpoints e).2
  obtain ⟨q,m,eq,v⟩ := cover I (ticket I x y R) (mandatory x y) nd simple avail keep
  refine ⟨q,m,v,?_⟩
  have same : charge I x y R q = charge I x y R vs := by unfold charge; rw [eq]
  rw [same]
  have le : vs.length ≤ size I :=
    Nat.le_succ_of_le (nodup_bound _ _ simple (fun _ _ => I.complete _))
  have mul := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le)
    (Prefix.quantum_nonneg I pos)
  rw [Prefix.quantum_eq] at mul
  have := lower I R e simple
  have := charge_le I x y pos vs
  grind

def budgetCount (N : Nat) := N * (2*Strip.cap (N+1)) + 1

theorem size_bound (x y : V) (R : Rat) {A : List V} (small : A.length ≤ I.vertices.length) :
    (rows I x y R A).length ≤ budgetCount I.vertices.length :=
  Nat.le_trans (table_count I _ _ (ticket_le I x y R) _)
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ small))

end Orienteering.Incident
