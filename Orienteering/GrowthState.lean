import Orienteering.GrowthClock

namespace Orienteering.Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

theorem joined (s : State V) (I : Instance V) (x y u v : V) :
    (s.merge I x y).rep u = (s.merge I x y).rep v ↔
      s.rep u = s.rep v ∨ (s.rep u = s.rep x ∧ s.rep v = s.rep y) ∨
      (s.rep u = s.rep y ∧ s.rep v = s.rep x) := by
  simp only [State.merge,column_eq]
  grind

theorem Sound.merge (a : Sound I A s) (ne : s.rep x ≠ s.rep y) :
    Sound I A (s.merge I x y) := by
  constructor
  · exact a.nodup.sublist List.filter_sublist
  · intro z
    have mx := a.listed x
    have mz := a.listed z
    simp [State.merge]
    grind
  · intro r m
    simp [State.merge] at m ⊢
    rw [a.root _ m.1,if_neg m.2]
  · intro z
    simp only [State.merge,column_eq]
    have hx := a.marked x
    have hy := a.marked y
    have hz := a.marked z
    by_cases e : s.rep z = s.rep x ∨ s.rep z = s.rep y
    · have eq : (if s.rep z = s.rep y then s.rep x else s.rep z) = s.rep x := by grind
      rw [eq,if_pos rfl,Bool.or_eq_true,hx,hy]
      constructor
      · rintro (⟨v,hv,h⟩ | ⟨v,hv,h⟩) <;> exact ⟨v,hv,by grind⟩
      · rintro ⟨v,hv,h⟩
        split at h
        · exact .inr ⟨v,hv,by assumption⟩
        exact .inl ⟨v,hv,h⟩
    · have d : s.rep z ≠ s.rep y := by grind
      rw [if_neg d,if_neg (show s.rep z ≠ s.rep x by grind),hz]
      constructor <;> rintro ⟨v,hv,h⟩ <;> exact ⟨v,hv,by grind⟩
  · intro z
    have hp := a.permanent z
    simp [State.active,State.merge] at hp ⊢
    grind
  · intro z
    have := a.balance x
    have := a.balance y
    have := a.balance z
    simp only [State.merge,column_eq]
    split <;> (try split) <;> grind
  · intro z
    have hp := a.spent z
    simp [State.active,State.merge] at hp ⊢
    grind
  · exact a.elapsed
  · intro u v sep
    exact a.feasible u v (fun h => sep ((joined ..).mpr (.inl h)))

theorem Sound.retire (a : Sound I A s)
    (finite : s.fixed (s.rep x) = false) (empty : s.cash (s.rep x) = 0) :
    Sound I A (s.retire x) := by
  refine ⟨a.nodup,a.listed,a.root,a.marked,?_,a.balance,?_,a.elapsed,a.feasible⟩
  · intro z
    have hp := a.permanent z
    simp [State.active,State.retire] at hp ⊢
    grind
  · intro z
    have hp := a.spent z
    simp [State.active,State.retire] at hp ⊢
    grind

theorem Sound.step (a : Sound I A s) (h : next I s = some o) :
    Sound I A (step I s o) := by
  obtain ⟨t,e⟩ := o
  cases e with
  | join x y => exact (a.advance h).merge (edge_time (chosen_link h)).1
  | deactivate x =>
    obtain ⟨live,finite,eq⟩ := chosen_expiry h
    apply (a.advance h).retire (x := x) finite
    have m : s.rep x ∈ s.live := live
    simp [State.advance,m,finite,eq]
    grind

theorem rank_drop (a : Sound I A s) (h : next I s = some o) :
    (step I s o).rank < s.rank := by
  obtain ⟨t,e⟩ := o
  cases e with
  | join x y =>
    have lt : (s.roots.filter (· != s.rep y)).length < s.roots.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,a.listed y,by simp⟩
    have le := List.length_filter_le (fun r => r != s.rep x && r != s.rep y) s.live
    simp only [step,change,State.merge,State.advance,State.rank,List.length_cons]
    omega
  | deactivate x =>
    have lt : (s.live.filter (· != s.rep x)).length < s.live.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,(chosen_expiry h).1,by simp⟩
    simp only [step,change,State.retire,State.advance,State.rank]
    omega

theorem coarser (I : Instance V) (s : State V) (o : Offer V) {u v : V}
    (e : s.rep u = s.rep v) : (step I s o).rep u = (step I s o).rep v := by
  obtain ⟨t,e'⟩ := o
  cases e' with
  | deactivate => exact e
  | join x y => exact (joined ..).mpr (.inl e)

theorem together (a : Sound I A s) {r : V} (fixed : A r = true)
    (done : next I s = none) : ∀ v, s.rep v = s.rep r := by
  intro v
  by_cases eq : s.rep v = s.rep r
  · exact eq
  exfalso
  have vr := a.listed v
  have rr := a.listed r
  have more : ¬ s.roots.length ≤ 1 := by
    intro few
    generalize s.roots = xs at *
    cases xs with
    | nil => simp at vr
    | cons x xs =>
      cases xs with
      | nil => simp at vr rr; exact eq (vr.trans rr.symm)
      | cons => simp at few
  rw [next,if_neg more,first_none] at done
  have ar := a.permanent r ((a.marked r).mpr ⟨r,fixed,rfl⟩)
  have m : ∃ p, link I s v r = some p := by
    simp only [link,if_neg eq]
    split
    · exact ⟨_,rfl⟩
    rw [if_pos (by exact .inr (.inl ar))]
    exact ⟨_,rfl⟩
  obtain ⟨p,mp⟩ := m
  have := link_in mp
  simp [done] at this

end Orienteering.Growth
