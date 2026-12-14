import Orienteering.GrowthTree
import Orienteering.Slack

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


section
omit [DecidableEq V]
variable {U W : Type}

theorem congr_total (xs : List U) {f g : U → Rat} (eq : ∀ u ∈ xs, f u = g u) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨hu,rest⟩ := List.forall_mem_cons.mp eq
    rw [total,total,hu,ih rest]

theorem total_append (f : U → Rat) (xs ys : List U) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => exact (Rat.zero_add _).symm
  | cons u xs ih => simp only [List.cons_append,total,ih,Rat.add_assoc]

theorem total_scale (xs : List U) (c : Rat) (f : U → Rat) :
    total (fun u => c * f u) xs = c * total f xs := by
  induction xs with
  | nil => exact (Rat.mul_zero _).symm
  | cons u xs ih => simp only [total,ih,Rat.mul_add]

theorem total_flat (xs : List U) (f : W → Rat) (g : U → List W) :
    total f (xs.flatMap g) = total (fun u => total f (g u)) xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih => rw [List.flatMap_cons,total_append,ih,total]

theorem swap (xs : List U) (ys : List W) (f : U → W → Rat) :
    total (fun x => total (f x) ys) xs =
      total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (sum_zero _).symm
  | cons u xs ih =>
    simp only [total]
    rw [Prune.Path.add_sum,ih]

theorem total_nonneg (xs : List U) {f : U → Rat} (pos : ∀ u ∈ xs, 0 ≤ f u) :
    0 ≤ total f xs := by
  rw [← sum_zero xs]
  exact Prune.Path.compare_sum _ _ _ pos

theorem one_le (xs : List U) {f : U → Rat} (pos : ∀ u ∈ xs, 0 ≤ f u) {x : U} (m : x ∈ xs) :
    f x ≤ total f xs := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp pos
    rw [total]
    rcases List.mem_cons.mp m with rfl | mx
    · have := total_nonneg _ q
      grind
    specialize ih q mx
    grind

end

theorem single_sum {xs : List V} (nd : xs.Nodup) (v : V) (f : V → Rat) :
    total (fun z => if z = v then f z else 0) xs = if v ∈ xs then f v else 0 := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨m,d⟩ := List.nodup_cons.mp nd
    rw [total,ih d]
    simp only [List.mem_cons]
    split <;> (try split) <;> (try split) <;> grind

/-- An amount to be charged to a finite block can be split among its members
up to any prescribed nonnegative remaining budgets. -/
theorem distribute {vs : List V} (nd : vs.Nodup) (cap : V → Rat) (pos : ∀ z, 0 ≤ cap z)
    (low : 0 ≤ t) (high : t ≤ total cap vs) :
    ∃ pay : V → Rat, (∀ z, 0 ≤ pay z ∧ pay z ≤ cap z) ∧ total pay vs = t := by
  induction vs generalizing t with
  | nil =>
    change t ≤ 0 at high
    exact ⟨fun _ => 0,fun z => ⟨Rat.le_refl,pos z⟩,by change (0 : Rat) = t; grind⟩
  | cons a vs ih =>
    obtain ⟨m,d⟩ := List.nodup_cons.mp nd
    rw [total] at high
    let firstPay := if t ≤ cap a then t else cap a
    have budget : 0 ≤ firstPay ∧ firstPay ≤ cap a ∧ 0 ≤ t - firstPay ∧
        t - firstPay ≤ total cap vs := by
      have := pos a
      have := total_nonneg vs (f := cap) (fun z _ => pos z)
      unfold firstPay
      split <;> grind
    obtain ⟨pay,b,eq⟩ := ih d budget.2.2.1 budget.2.2.2
    refine ⟨fun z => if z = a then firstPay else pay z,?_,?_⟩
    · intro z
      dsimp only
      split
      · next e => subst z; exact ⟨budget.1,budget.2.1⟩
      exact b z
    · rw [total,if_pos rfl]
      have rest : total (fun z => if z = a then firstPay else pay z) vs = total pay vs :=
        congr_total _ (fun z hz => if_neg (fun (e : z = a) => m (e ▸ hz)))
      rw [rest,eq]
      grind

/-- Sum over a block indexed by a representative. -/
def groupSum (I : Instance V) (s : State V) (r : V) (f : V → Rat) :=
  total (fun z => if s.rep z = r then f z else 0) I.vertices

theorem group_congr (r : V) {f g : V → Rat} (he : ∀ z, s.rep z = r → f z = g z) :
    groupSum I s r f = groupSum I s r g := by
  apply congr_total
  intro z _
  split
  · exact he z ‹_›
  rfl

theorem group_sub (I : Instance V) (s : State V) (r : V) (f g : V → Rat) :
    groupSum I s r (fun z => f z - g z) = groupSum I s r f - groupSum I s r g := by
  unfold groupSum
  rw [← sum_sub]
  apply congr_total
  intro z _
  split <;> grind

theorem group_merge (I : Instance V) (s : State V) {x y : V}
    (r : V) (f : V → Rat) (m : r ≠ s.rep y) :
    groupSum I (s.merge I x y) r f =
      if r = s.rep x then groupSum I s (s.rep x) f + groupSum I s (s.rep y) f
      else groupSum I s r f := by
  unfold groupSum
  simp only [State.merge,column_eq]
  split
  · rw [← Prune.Path.add_sum]
    apply congr_total
    intro z _
    split <;> (try split) <;> (try split) <;> grind
  · apply congr_total
    intro z _
    grind

/-- Convert vertex sums to sums of block prices. -/
theorem regroup (a : Sound I A s) (g : Region V → Rat) (f : V → Rat) :
    total (fun z => g (s.cell z) * f z) I.vertices =
    total (fun r => g (s.cell r) * groupSum I s r f) s.roots := by
  unfold groupSum
  simp only [← total_scale]
  rw [swap s.roots I.vertices (fun r z => g (s.cell r) * (if s.rep z = r then f z else 0))]
  apply congr_total
  intro z _
  have eq := single_sum a.nodup (s.rep z) (fun r => g (s.cell r) * f z)
  rw [if_pos (a.listed z)] at eq
  have cell : s.cell (s.rep z) = s.cell z := by
    unfold State.cell
    rw [a.root _ (a.listed z)]
  rw [cell] at eq
  rw [← eq]
  apply congr_total
  intro r _
  split <;> (try split) <;> grind

end Orienteering.Growth
