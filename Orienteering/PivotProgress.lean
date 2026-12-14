import Orienteering.PivotLimits

namespace Orienteering.Discount

open DP Growth
variable {V E : Type} [DecidableEq V] [DecidableEq E] {u v x y : V}
  {a e : E} {es ds : List E} {ends : E → V × V} {w d f : E → Rat}
  {t s : Rat}

variable {bs : List (Block V)} {b : Block V} {W : Type} [DecidableEq W] {ports : E → W × W}

omit [DecidableEq E] [DecidableEq V] [DecidableEq W]


def freeCount (es : List E) (w : E → Rat) := (es.filter (openArc w)).length

theorem free_sub (sup : supported es w d) :
    es.filter (openArc (advance w d t)) =
      (es.filter (openArc w)).filter (openArc (advance w d t)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e m
  cases h : openArc w e with
  | true => simp
  | false =>
    have z : d e = 0 := by
      by_cases he : d e = 0
      · exact he
      rw [sup.1 e m he] at h
      contradiction
    have eq : advance w d t e = w e := by unfold advance; grind
    simp only [Bool.and_false,openArc,eq]
    exact h

theorem free_drop (sup : supported es w d) (m : e ∈ es) (nz : d e ≠ 0)
    (bound : advance w d t e = 0 ∨ advance w d t e = 1) :
    freeCount es (advance w d t) < freeCount es w := by
  unfold freeCount
  rw [free_sub sup]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨e,List.mem_filter.mpr ⟨m,sup.1 _ m nz⟩,by simp only [openArc,decide_eq_true_eq]; grind⟩

theorem hit_progress (sup : supported es w d) (hit : Limit.hit (limits ends es bs w d) t) :
    freeCount es (advance w d t) < freeCount es w ∨
      ∃ b ∈ bs, mass ends es (advance w d t) b = 2 := by
  obtain ⟨r,mem,p,eq⟩ := hit
  rcases (limits_mem _).mp mem with ((⟨e,m,rfl⟩ | ⟨e,m,rfl⟩) | ⟨b,m,rfl⟩)
  · dsimp only at eq p
    exact Or.inl (free_drop sup m (by grind) (.inl (by unfold advance; grind)))
  · dsimp only at eq p
    exact Or.inl (free_drop sup m (by grind) (.inr (by unfold advance; grind)))
  · refine Or.inr ⟨b,m,?_⟩
    rw [mass_advance]
    simp only [limitBlock] at eq
    split at eq <;> dsimp only at eq <;> grind

end Orienteering.Discount
