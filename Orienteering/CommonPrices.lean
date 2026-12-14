import Orienteering.EdgeAdjacent

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

/-- Remove charges supported on blocks absent from the other history.
The retained rows are for the proof alone. -/
def sharedRows (H : Region V → Prop) (us : V → List (Atom V)) (v : V) :=
  (us v).filter fun d => decide (H d.cell)

def weightOf (H : Region V → Prop) (D : Region V) : Rat := if H D then 1 else 0

omit [DecidableEq V] in
theorem weight_ok (clear : ¬ H full) : Weights (weightOf H) := by
  refine ⟨if_neg clear,?_⟩
  intro D; unfold weightOf; split <;> grind

def Inside (H : Region V → Prop) (D : Region V) := fun R => H R ∧ Prune.Sub R D

def measured (H : Region V → Prop) (us : V → List (Atom V)) (v : V) :=
  total (fun d => weightOf H d.cell * d.price) (us v)

theorem measured_sum (l : Ledger I A lam fs s us) (H : Region V → Prop) :
    total (measured H us) I.vertices = prices fs (weightOf H) := by
  rw [← l.measure,total_flat]
  rfl

section
omit [DecidableEq V]

theorem measured_pos (H : Region V → Prop) (us : V → List (Atom V)) (v : V) :
    0 ≤ measured H us v := by
  apply total_nonneg
  intro d _
  have := d.nonneg
  unfold weightOf; split <;> grind

theorem measured_eq (H : Region V → Prop) (us : V → List (Atom V)) (v : V) (D : Region V) :
    measured (Inside H D) us v = total (internal D) (sharedRows H us v) := by
  unfold measured sharedRows
  induction us v with
  | nil => rfl
  | cons d ds ih =>
    rw [total,ih]
    by_cases h : H d.cell <;> by_cases k : Prune.Sub d.cell D <;>
      simp [weightOf,Inside,internal,h,k,total,Rat.zero_mul,Rat.zero_add,Rat.one_mul]

theorem retained_le (H : Region V → Prop) (us : V → List (Atom V)) (v : V) :
    total Atom.price (sharedRows H us v) ≤ total Atom.price (us v) := by
  unfold sharedRows
  induction us v with
  | nil => exact Rat.le_refl
  | cons d ds ih =>
    rw [total,List.filter_cons]
    have := d.nonneg
    split <;> (try rw [total]) <;> grind

theorem measured_le (H : Region V → Prop) (D : Region V) (us : V → List (Atom V)) (v : V) :
    measured (Inside H D) us v ≤ total Atom.price (us v) := by
  apply Prune.Path.compare_sum
  intro d _
  have := d.nonneg
  unfold weightOf; split <;> grind

end

theorem missing_total (l : Ledger I A lam fs s us) (excl : ∀ D, Block fs s D → ¬ H D) :
    prices fs (weightOf H) = 0 := by
  rw [← measured_sum l]
  refine Eq.trans (congr_total I.vertices ?_) (sum_zero _)
  intro v _
  refine Eq.trans (congr_total (us v) ?_) (sum_zero _)
  intro d m
  rw [weightOf,if_neg (excl d.cell (l.valid v d m).1),Rat.zero_mul]

theorem outside_zero (l : Ledger I A lam fs s us) (out : ¬ D v) :
    measured (Inside H D) us v = 0 := by
  refine Eq.trans (congr_total (us v) ?_) (sum_zero _)
  intro d m
  rw [weightOf,if_neg (fun h => out (h.2 (l.valid v d m).2)),Rat.zero_mul]

end

end Orienteering.Growth.Param
