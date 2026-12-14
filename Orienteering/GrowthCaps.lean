import Orienteering.GrowthRoute

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


open Prune.Path
variable {rows : V → List (Atom V)} {limit μ η : Rat}

/-- A vertex can only pay prices of blocks containing it. The bound is the
elapsed growth time, even when the input reward is very large. -/
theorem Ledger.row_time (l : Ledger I A lam fs s rows) (h : History I A lam fs s) (z : V) :
    total Atom.price (rows z) ≤ time fs := by
  let g := fun v => total (atVertex z) (rows v)
  have pos : ∀ v ∈ I.vertices, 0 ≤ g v := by
    intro v _
    apply total_nonneg
    intro d _
    unfold atVertex
    split
    · exact d.nonneg
    exact Rat.le_refl
  have row : g z = total Atom.price (rows z) := by
    apply congr_total
    intro d m
    exact if_pos (l.valid z d m).2
  have eq := l.at_eq h z
  rw [total_flat] at eq
  rw [← row]
  have upper : total g I.vertices ≤ time fs := by
    change total g I.vertices = s.age z at eq
    rw [eq]
    exact h.age_le z
  exact Rat.le_trans (one_le _ pos (I.complete z)) upper

theorem Ledger.rule_full (l : Ledger I A lam fs s rows) (rule : Rule fs D)
    (z : V) (dz : D z) : lam * I.w z ≤ total Atom.price (rows z) := by
  have paid := (l.saturated _ rule z dz).2
  refine Rat.le_trans paid (Prune.Path.compare_sum _ _ _ ?_)
  intro d _
  unfold internal
  split
  · exact Rat.le_refl
  exact d.nonneg

def cap (a b : Rat) := if a ≤ b then a else b

/-- Two adjacent multipliers use the earlier price. Only the difference of
the capped penalties is charged to a vertex. -/
structure Adjacent (I : Instance V) (μ lam limit η : Rat) : Prop where
  order : μ ≤ lam
  tolerance : 0 ≤ η
  close : ∀ z, cap (lam * I.w z) limit ≤ cap (μ * I.w z) limit + η

theorem Ledger.earlier (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (adj : Adjacent I μ lam limit η) (deadline : time fs ≤ limit)
    {X : Region V} (incl : ∀ z, A z = true → X z) :
    Allocation I h.hierarchy X rows μ η := by
  refine ⟨adj.tolerance,l.valid,?_,?_⟩
  · intro z out
    have small := Rat.le_trans (l.row_time h z) deadline
    have az : A z = false := by have := incl z; grind
    have bound := l.cap z az
    have diff := adj.close z
    unfold Growth.cap at diff
    split at diff <;> split at diff <;> grind
  · intro C rule
    left
    intro z cz
    obtain ⟨az,pay⟩ := l.saturated C rule z cz
    exact ⟨_,Rat.mul_le_mul_of_nonneg_right adj.order (I.positive z),l.cap z az,by
      have := adj.tolerance
      grind⟩

theorem large_retained (I : Instance V) (pos : 0 ≤ lam) (start : A x = true)
    (bound : ∀ z, I.d x z ≤ limit) {v : V} (high : limit < lam * I.w v) :
    v ∈ treeSet I A lam := by
  have h := (record I A pos).1
  obtain ⟨rows,l⟩ := h.ledger
  by_cases kept : v ∈ treeSet I A lam
  · exact kept
  obtain ⟨D,rule,inside,_⟩ := h.pruned.1.cover (x := v) trivial kept
  have low := l.rule_full rule v inside
  have up := l.row_time h v
  have deadline := h.deadline start bound
  grind

/-- The upper endpoint can be computed before considering any comparison walk. -/
def peak (g : V → Rat) : List V → Rat
  | [] => 0
  | z :: vs =>
    let tail := peak g vs
    if g z ≤ tail then tail else g z

omit [DecidableEq V] in
theorem peak_nonneg (g : V → Rat) (vs : List V) : 0 ≤ peak g vs := by
  induction vs with
  | nil => exact Rat.le_refl
  | cons z vs ih =>
    simp only [peak]
    split <;> grind

omit [DecidableEq V] in
theorem peak_ge (g : V → Rat) {vs : List V} (m : x ∈ vs) : g x ≤ peak g vs := by
  induction vs with
  | nil => contradiction
  | cons z vs ih =>
    simp only [peak]
    rcases List.mem_cons.mp m with rfl | into
    · split <;> grind
    specialize ih into
    split <;> grind

def radius (I : Instance V) (x : V) := peak (I.d x) I.vertices

def upper (I : Instance V) (limit : Rat) :=
  peak (fun z => if 0 < I.w z then (limit+1)/I.w z else 0) I.vertices

omit [DecidableEq V] in
theorem upper_high (I : Instance V) (limit : Rat) (v : V) (p : 0 < I.w v) :
    limit < upper I limit * I.w v := by
  have lo := peak_ge (fun z => if 0 < I.w z then (limit+1)/I.w z else 0) (I.complete v)
  simp only [if_pos p] at lo
  have mul := Rat.mul_le_mul_of_nonneg_right lo (I.positive v)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at mul
  unfold upper
  grind

theorem upper_covers (I : Instance V) (start : A x = true) (bound : ∀ z, I.d x z ≤ limit)
    (v : V) (pos : 0 < I.w v) : v ∈ treeSet I A (upper I limit) :=
  large_retained I (peak_nonneg ..) start bound (upper_high I limit v pos)

theorem upper_reward (I : Instance V) (start : A x = true) (bound : ∀ z, I.d x z ≤ limit)
    (zs : List V) : value I zs ≤ value I (treeSet I A (upper I limit)) := by
  rw [Strip.same_value,Strip.same_value]
  apply Prune.Path.compare_sum
  intro z _
  have := I.positive z
  by_cases pos : 0 < I.w z
  · have m := upper_covers I start bound z pos
    simp only [if_pos m]
    split <;> grind
  split <;> split <;> grind

end Orienteering.Growth
