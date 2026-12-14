import Orienteering.ParamLocked

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {b c : State V} {e d : Rat}


theorem nodup_length {xs ys : List V} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨m,h⟩ := List.nodup_cons.mp nd
    have ma : a ∈ ys := sub (.head _)
    have tail : xs ⊆ ys.filter (· != a) := by
      intro z mem
      exact List.mem_filter.mpr ⟨sub (.tail _ mem),by simp; grind⟩
    have lt : (ys.filter (· != a)).length < ys.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,ma,by simp⟩
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih h tail) lt)

theorem ActiveMatch.rate (h : ActiveMatch s q) (a : Sound I A s) (b : Sound I A q)
    (g : Region V → Rat) : rate s g = rate q g := by
  let f := fun u v => if v = q.rep u then g (s.cell u) * s.increase 1 u else 0
  have left : Param.rate s g = total (fun u => total (f u) q.roots) s.roots := by
    refine congr_total _ ?_
    intro r _
    have one := single_sum b.nodup (q.rep r) (fun _ => g (s.cell r) * s.increase 1 r)
    rw [if_pos (b.listed r)] at one
    exact one.symm
  rw [left,swap]
  apply congr_total
  intro v mv
  have one := single_sum a.nodup (s.rep v) (fun _ => g (q.cell v) * q.increase 1 v)
  rw [if_pos (a.listed v)] at one
  refine Eq.trans (congr_total _ ?_) one
  intro u mu
  have transfer (r t : V) (eq : q.rep r = q.rep t) : s.active r ↔ s.active t := by
    rw [h.live,h.live]
    unfold State.active
    rw [eq]
  by_cases live : s.active u
  · have cell := h.cell u live
    have iff : v = q.rep u ↔ u = s.rep v := by
      have eq : s.cell u v ↔ q.cell u v := by rw [cell]
      simp only [State.cell,a.root _ mu,b.root _ mv] at eq
      grind
    by_cases e : v = q.rep u
    · have eq : q.rep v = q.rep u := (b.root _ mv).trans e
      have av := (h.live v).mp ((transfer v u eq).mpr live)
      have ce : s.cell u = q.cell v := by
        rw [cell]; funext z; simp only [State.cell,eq]
      simp only [f,if_pos e,if_pos (iff.mp e),ce,State.increase,if_pos live,if_pos av]
    simp only [f,if_neg e,if_neg (mt iff.mpr e)]
  · have no (e : u = s.rep v) : ¬ q.active v := by
      intro act
      have eq : s.rep u = s.rep v := (a.root _ mu).trans e
      have active := (h.live v).mpr act
      unfold State.active at live active
      exact live (eq.symm ▸ active)
    simp only [f,State.increase,if_neg live,Rat.mul_zero,ite_self]
    split
    · next e => rw [if_neg (no e),Rat.mul_zero]
    rfl

omit [DecidableEq V] in
theorem bounded_total {xs : List V} {f : V → Rat} (le : ∀ z, f z ≤ t) :
    total f xs ≤ (xs.length : Rat)*t := by
  induction xs with
  | nil => simp [total,Rat.zero_mul,Rat.le_refl]
  | cons z xs ih =>
    have := le z
    rw [total,List.length_cons,Rat.natCast_add,Rat.add_mul]
    grind

theorem reserve_diff (I : Instance V) (s : State V) (z : V) (d : Rat) :
    reserveAt s z - reserveAt (s.advance I d) z =
      if s.rep z = z ∧ s.active z ∧ s.fixed z = false then d else 0 := by
  simp only [reserveAt,State.advance,column_eq,State.active]
  by_cases eq : s.rep z = z
  · simp only [eq,if_true,true_and]
    split <;> grind
  simp only [eq,false_and,if_false]
  grind

theorem debit_all (I : Instance V) (s q : State V) (r : V) (pos : 0 ≤ d) :
    groupSum I q r (reserveAt s) - groupSum I q r (reserveAt (s.advance I d))
      ≤ (I.vertices.length : Rat)*d := by
  rw [← group_sub]
  apply bounded_total
  intro z
  simp only [reserve_diff]
  split <;> (try split) <;> grind

/-- With identical active blocks there is at most one paying representative
of the smaller partition inside a given larger block. -/
theorem ActiveMatch.debit (h : ActiveMatch s q) (I : Instance V) (b : Sound I A q)
    (pos : 0 ≤ d) (r : V) (m : r ∈ q.roots) :
    groupSum I q r (reserveAt s) - groupSum I q r (reserveAt (s.advance I d))
      ≤ (if r ∈ q.live then d else 0) := by
  rw [← group_sub]
  have one := single_sum I.once (s.rep r) (fun _ => if r ∈ q.live then d else 0)
  rw [if_pos (I.complete _)] at one
  rw [← one]
  apply Prune.Path.compare_sum
  intro z _
  simp only [reserve_diff]
  by_cases hit : q.rep z = r ∧ s.rep z = z ∧ s.active z ∧ s.fixed z = false
  · obtain ⟨e,root,active,finite⟩ := hit
    have matchCell := h.cell z active
    have live : r ∈ q.live := by
      have a := (h.live z).mp active
      unfold State.active at a
      rwa [e] at a
    have mem : s.cell z r := by rw [matchCell]; exact (b.root _ m).trans e.symm
    have same : z = s.rep r := root.symm.trans (Eq.symm mem)
    rw [if_pos e,if_pos ⟨root,active,finite⟩,if_pos same,if_pos live]
    exact Rat.le_refl
  split <;> split <;> (try split) <;> (try split) <;> grind

end Orienteering.Growth.Param
