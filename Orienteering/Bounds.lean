import Orienteering.Reduction

/-! Work of the outer reduction in the unit-cost arithmetic model. The
bounds count oracle calls and explicitly traversed lists separately. -/
namespace Orienteering

variable {V W : Type}

theorem flat_bound {xs : List V} {f : V → List W} {k : Nat}
    (h : ∀ x ∈ xs, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x (.head _)
    have htail := ih (fun y hy => h y (.tail _ hy))
    omega

variable (I : Instance V) [DecidableEq V] (L : Lists V)

def queries (s t : V) : List (V × V) :=
  (pivots I s t).flatMap (fun u => [(s,u),(u,t)])

theorem pivots_le (s t : V) : (pivots I s t).length ≤ I.vertices.length :=
  List.length_filter_le _ _

theorem queries_le (s t : V) : (queries I s t).length ≤ I.vertices.length * 2 :=
  Nat.le_trans (flat_bound (k := 2) (fun _ _ => Nat.le_refl _))
    (Nat.mul_le_mul_right _ (pivots_le I s t))

/-- Only the lists on distinct endpoints occur in the computation. -/
def SizeBound (m r : Nat) : Prop :=
  ∀ a b, a ≠ b → (L a b).length ≤ m ∧ ∀ p ∈ L a b, p.length ≤ r

theorem candidate_bounds {m r : Nat} (h : SizeBound L m r) (s t : V) :
    (candidates I L s t).length ≤ I.vertices.length * (m + m) ∧
    ∀ p ∈ candidates I L s t, p.length ≤ r + 1 := by
  constructor
  · apply Nat.le_trans _ (Nat.mul_le_mul_right (m + m) (pivots_le I s t))
    apply flat_bound
    intro u hu
    have ⟨hus, hut⟩ := of_decide_eq_true (List.mem_filter.mp hu).2
    simp only [arms, List.length_append, List.length_map]
    exact Nat.add_le_add (h s u hus.symm).1 (h u t hut).1
  · intro p hp
    obtain ⟨u, hu, hmem⟩ := List.mem_flatMap.mp hp
    have ⟨hus, hut⟩ := of_decide_eq_true (List.mem_filter.mp hu).2
    rcases List.mem_append.mp hmem with hl | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
      simpa using Nat.add_le_add_right ((h s u hus.symm).2 q hq) 1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact Nat.add_le_add_right ((h u t hut).2 q hq) 1

/-- Charge one unit per visited cell in each membership test, with an
additional unit for the end of the list. For two reward evaluations the
upper bound is twice the number of vertices times the longest route size
plus terminal tests. The remaining terms cover two list traversals and
the feasibility and reward comparisons. -/
def scanCharge (n width : Nat) : Nat := 2 * n * (width + 3) + 2 * (width + 1) + 2

def scanWork (s t : V) (B : Rat) (n : Nat) : List (List V) → Nat
  | [] => 0
  | p :: ps => scanCharge n (max p.length (best I s t B ps).length) + scanWork s t B n ps

theorem scan_bounds (s t : V) (B : Rat) (xs : List (List V)) (r : Nat)
    (h : ∀ p ∈ xs, p.length ≤ r) :
    (best I s t B xs).length ≤ r ∧
    scanWork I s t B I.vertices.length xs ≤ xs.length * scanCharge I.vertices.length r := by
  induction xs with
  | nil => simp [best, scanWork]
  | cons x xs ih =>
    have hx := h x (.head _)
    have ⟨hr, hb⟩ := ih (fun p hp => h p (.tail _ hp))
    constructor
    · simp only [best]; split <;> assumption
    · rw [scanWork, List.length_cons, Nat.succ_mul, Nat.add_comm _ (scanCharge _ r)]
      apply Nat.add_le_add _ hb
      have hm := Nat.max_le.mpr ⟨hx, hr⟩
      unfold scanCharge
      apply Nat.add_le_add_right
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hm 3)
      · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hm 1)

theorem reduction_work {m r : Nat} (h : SizeBound L m r) (s t : V) (B : Rat) :
    (queries I s t).length ≤ I.vertices.length * 2 ∧
    (candidates I L s t).length ≤ I.vertices.length * (m + m) ∧
    (solve I L s t B).length ≤ r + 1 ∧
    scanWork I s t B I.vertices.length (candidates I L s t) ≤
      I.vertices.length * (m + m) * scanCharge I.vertices.length (r + 1) := by
  obtain ⟨hc, hw⟩ := candidate_bounds I L h s t
  obtain ⟨hr, hb⟩ := scan_bounds I s t B _ _ hw
  exact ⟨queries_le I s t, hc, hr, Nat.le_trans hb (Nat.mul_le_mul_right _ hc)⟩

end Orienteering
