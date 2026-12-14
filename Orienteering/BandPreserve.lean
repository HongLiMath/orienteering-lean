import Orienteering.BandNear

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

theorem equal_direct (nn : 0 ≤ t)
    (l : keep I p z t u) (r : keep I p z t v) (ok : allowed p z t (u,v)) :
    (working I p z t nn).d u v = I.d u v := by
  have a : allowed (projection I p z t) z t (u,v) := by
    simpa only [allowed,projection,image_center,kept l,kept r] using ok
  rw [working,same _ nn a]
  change I.d (image I p z t u) (image I p z t v) = _
  rw [kept l,kept r]

theorem split_at (f : V → V → Rat) (xs : List V) (z : V) (ys : List V) :
    Strip.along f (xs++z::ys) = Strip.along f (xs++[z]) + Strip.along f (z::ys) := by
  induction xs with
  | nil => simp [Strip.along,Rat.zero_add]
  | cons u xs ih =>
    cases xs with
    | nil => simp [Strip.along,Rat.add_zero]
    | cons v xs =>
      simp only [List.cons_append,Strip.along] at ih ⊢
      grind

theorem agrees_along {J : Instance V}
    (same : ∀ u ∈ vs, ∀ v ∈ vs, J.d u v = I.d u v) :
    Strip.along J.d vs = Strip.along I.d vs := by
  induction vs with
  | nil => rfl
  | cons u vs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      rw [Strip.along,Strip.along,same u (.head _) v (.tail _ (.head _))]
      exact congrArg (I.d u v + ·) (ih fun _ m _ n => same _ (.tail _ m) _ (.tail _ n))

theorem Contact.same_length (h : Contact I a z R t c vs) :
    Strip.along (working I (I.d a) z t h.nn).d vs = Strip.along I.d vs := by
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem h.member
  rw [split_at _ ls z rs,split_at I.d ls z rs]
  have tt := h.nn
  have sub : ls++[z] ⊆ ls++z::rs := by
    intro u m
    rcases List.mem_append.mp m with m|m
    · exact List.mem_append.mpr (.inl m)
    rw [List.mem_singleton.mp m]
    exact List.mem_append.mpr (.inr (.head _))
  obtain ⟨low,high⟩ := h.sides
  congr 1
  · apply agrees_along
    intro u m v n
    refine equal_direct h.nn (h.keep_all (sub m)) (h.keep_all (sub n)) ?_
    have := low u m
    have := low v n
    simp [allowed]
    grind
  apply agrees_along
  intro u m v n
  refine equal_direct h.nn (h.keep_all (List.mem_append.mpr (.inr m)))
    (h.keep_all (List.mem_append.mpr (.inr n))) ?_
  have := high u m
  have := high v n
  simp [allowed]
  grind

theorem Contact.preserved [DecidableEq V] (h : Contact I a z R t c (route x y xs)) :
    let J := working I (I.d a) z t h.nn
    length J x y xs = length I x y xs ∧ reward J x y xs = reward I x y xs ∧
    ∀ v ∈ route x y xs, projection I (I.d a) z t v = I.d a v := by
  intro J
  refine ⟨?_,?_,fun _ m => congrArg (I.d a) (kept (h.keep_all m))⟩
  · rw [← Strip.route_length,← Strip.route_length]; exact h.same_length
  suffices ∀ us, Orienteering.collect J (route x y xs) us =
      Orienteering.collect I (route x y xs) us from this I.vertices
  intro us
  induction us with
  | nil => rfl
  | cons v us ih =>
    rw [Orienteering.collect,Orienteering.collect,ih]
    by_cases m : v ∈ route x y xs
    · rw [if_pos m,if_pos m]
      exact congrArg (· + _) (show J.w v = I.w v from if_pos (h.keep_all m))
    rw [if_neg m,if_neg m]

end Orienteering.Discount.Carve.Band.Boundary
