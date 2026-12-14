import Orienteering.BandChannel

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
variable {pre post : List V} {l r : Rat}

/-- The analysis of an interior window uses its two adjacent gaps,
including all the rewards between either endpoint and the window. -/
structure Interior (I : Instance V) (a x y u v : V) (R t : Rat)
    (xs ys : List V) : Prop where
  contacts : Contacts I a R t [u,v] (route x y xs)
  sub : List.IsInfix (route u v ys) (route x y xs)
  first : I.d a x < I.d a u
  middle : I.d a u < I.d a v
  last : I.d a v < I.d a y
  band : ∀ z ∈ route u v ys, I.d a u - t ≤ I.d a z ∧ I.d a z ≤ I.d a v + t

theorem interior (pos : 0 < R) (nn : 0 ≤ t) (sm : 5*t ≤ R)
    (lim : Strip.Limited I a R (route x y xs)) (jumps : Strip.Small I a R (route x y xs))
    (radius : ∀ z ∈ route x y xs, ∀ w ∈ route x y xs, I.d z w ≤ envelope I t)
    (eq : route x y xs = pre ++ route u v ys ++ post)
    (first : x ∈ pre) (last : y ∈ post)
    (h : Border I a t l r u v ys pre post)
    (lo : Quiet I a t (8*R) l (route x y xs)) (hi : Quiet I a t (8*R) r (route x y xs))
    (large : ∃ e ∈ Grid.pairs (route u v ys), Grid.bad I a e ∧ t < I.d e.1 e.2) :
    Interior I a x y u v R t xs ys := by
  obtain ⟨left,right⟩ := window_contacts pos nn sm lim jumps eq h lo hi
  have cu := left.resolve_left (List.ne_nil_of_mem first)
  have cv := right.resolve_left (List.ne_nil_of_mem last)
  have bd : ∀ z ∈ route u v ys, I.d a u-t ≤ I.d a z ∧ I.d a z ≤ I.d a v+t := by
    intro z mz
    rw [eq] at cu cv
    have hl : Contact I a u R t l (pre ++ u::((ys++[v])++post)) := by
      simpa [route] using cu
    have hr : Contact I a v R t r ((pre++u::ys) ++ v::post) := by
      simpa [route] using cv
    have sub : route u v ys ⊆ (pre++u::ys) ++ [v] := by
      rw [List.append_assoc]
      exact fun _ m => List.mem_append.mpr (.inr m)
    refine ⟨hl.sides.2 z ?_,hr.sides.1 z (sub mz)⟩
    rcases List.mem_cons.mp mz with rfl|m
    · exact .head _
    exact .tail _ (List.mem_append.mpr (.inl m))
  refine ⟨?_,⟨pre,post,eq.symm⟩,by have := h.before _ first; have := h.start; grind,?_,
    by have := h.finish; have := h.after _ last; grind,bd⟩
  · intro z m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨⟨l,cu⟩,radius _ cu.member⟩
    exact ⟨⟨r,cv⟩,radius _ cv.member⟩
  obtain ⟨e,m,bad,big⟩ := large
  have start := bd _ (ends_mem m).1
  have all : e ∈ Grid.pairs (route x y xs) := by
    rw [eq]
    exact (Strip.pairs_join ..).mpr (.inl ((Strip.pairs_join ..).mpr (.inr (.inl m))))
  have hub := cu.near
  by_cases back : I.d a v ≤ I.d a u
  · exact False.elim (Rat.not_le.mpr big (lo.short all bad (by grind) (by grind)))
  exact Rat.not_le.mp back

theorem Interior.inside (d : Interior I a x y u v R t xs ys) (nn : 0 ≤ t)
    (A : V → Bool) :
    (channel I (I.d a) u v t A).Legal (steps u v ys) := by
  apply channel_steps
  intro z m
  have b := d.band z m
  exact Bool.and_eq_true _ _ |>.mpr
    ⟨d.contacts.retained (d.sub.sublist.subset m),decide_eq_true ⟨by grind,by grind⟩⟩

end Orienteering.Discount.Carve.Band.Boundary
