import Orienteering.RoundingStep

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {all : List (Block V)} {I : Instance V} {qs : List (V × V)}

namespace State
variable {z z' : State V E}


theorem Valid.stopped (h : Valid ends ds all qs z) (stop : next I ends f z = none) :
    binary z.es z.w := by
  rw [next] at stop
  split at stop
  · contradiction
  exact direction_complete (Option.map_eq_none_iff.mp stop) h.box (h.bal.integral h.nest.flat I)

theorem Valid.step (h : Valid ends ds all qs z) (lam : Nested all) (avoid : Avoids all qs)
    (pos : ∀ e ∈ ds, 0 ≤ f e) (step : next I ends f z = some z') :
    Valid ends ds all qs z' ∧ cost ends f z' ≤ cost ends f z ∧ rank ends z' < rank ends z := by
  unfold next at step
  split at step
  · next r hit =>
    cases step
    have m : r ∈ z.bs := List.mem_of_find?_eq_some hit
    have mass2 : mass ends z.es z.w r = 2 := of_decide_eq_true
      (List.find?_some (p := fun b => decide (mass ends z.es z.w b = 2)) hit)
    exact ⟨⟨h.nd.sublist List.filter_sublist,fun _ k => h.keys (List.mem_filter.mp k).1,
      fun _ k => h.box _ (List.mem_filter.mp k).1,h.bal.shrink h.nest avoid m mass2 I,
      h.out.shrink I r,h.nest.next lam m I⟩,
      shrink_bill h.nest lam m h.box (fun _ k => pos _ (h.keys k)) ends I,rank_shrink m I ends⟩
  next miss =>
    obtain ⟨d,dir,rfl⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨box,eq,price,ub,prog⟩ := pivot_spec ends f z.bs h.nd h.box dir
    simp only [move,cache_eq]
    exact ⟨⟨h.nd,h.keys,box,h.bal.move h.nest.flat eq,h.out,h.nest⟩,price,rank_step miss ub prog⟩

def run (I : Instance V) (ends : E → V × V) (f : E → Rat) (z : State V E) : Nat → State V E
  | 0 => z
  | k+1 =>
    match next I ends f z with
    | none => z
    | some z' => run I ends f z' k

omit [DecidableEq V] [DecidableEq E] in
theorem rank_zero (h : rank ends z ≤ 0) : binary z.es z.w := by
  have k : freeCount z.es z.w = 0 := by unfold rank at h; omega
  intro e m
  by_cases p : z.w e = 0 ∨ z.w e = 1
  · exact p
  have ne : openArc z.w e := by simp only [openArc,decide_eq_true_eq]; grind
  have bad := List.mem_filter.mpr ⟨m,ne⟩
  unfold freeCount at k
  rw [List.length_eq_zero_iff.mp k] at bad
  contradiction

theorem run_spec (I : Instance V) (h : Valid ends ds all qs z) (lam : Nested all)
    (avoid : Avoids all qs) (pos : ∀ e ∈ ds, 0 ≤ f e) {k : Nat} (fuel : rank ends z ≤ k) :
    let out := run I ends f z k
    Valid ends ds all qs out ∧ binary out.es out.w ∧ cost ends f out ≤ cost ends f z := by
  induction k generalizing z with
  | zero => exact ⟨h,rank_zero fuel,Rat.le_refl⟩
  | succ k ih =>
    rw [run]
    cases step : next I ends f z with
    | none => exact ⟨h,h.stopped step,Rat.le_refl⟩
    | some z' =>
      obtain ⟨h',le,lt⟩ := h.step lam avoid pos step
      obtain ⟨ok,bin,ub⟩ := ih h' (by omega)
      exact ⟨ok,bin,Rat.le_trans ub le⟩


end State

end Orienteering.Discount
