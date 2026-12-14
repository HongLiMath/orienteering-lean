import Orienteering.BandReturn

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {pre post : List V} {l r : Rat}

theorem window_contacts (pos : 0 < R) (nn : 0 ≤ t) (sm : 5*t ≤ R)
    (lim : Strip.Limited I a R vs) (jumps : Strip.Small I a R vs)
    (eq : vs = pre ++ route x y xs ++ post)
    (h : Border I a t l r x y xs pre post)
    (lo : Quiet I a t (8*R) l vs) (hi : Quiet I a t (8*R) r vs) :
    (pre = [] ∨ Contact I a x R t l vs) ∧ (post = [] ∨ Contact I a y R t r vs) := by
  have seg : List.IsInfix (route x y xs) vs := ⟨pre,post,eq.symm⟩
  obtain ⟨xm,ym⟩ := Strip.endpoints (Strip.route_ends x y xs)
  constructor
  · by_cases empty : pre = []
    · exact .inl empty
    obtain ⟨ws,u,rfl⟩ := Orienteering.Prefix.snoc empty
    have edge : List.IsInfix [u,x] vs :=
      ⟨ws,(xs++[y])++post,by simp [eq,route]⟩
    have step := (small_segment jumps edge).1
    have start := h.start
    have bd := h.before u (List.mem_append.mpr (.inr (.head _)))
    exact .inr ⟨pos,nn,sm,by grind,seg.sublist.subset xm,lo,lim⟩
  cases post with
  | nil => exact .inl rfl
  | cons v tail =>
    have edge : List.IsInfix [y,v] vs :=
      ⟨pre++x::xs,tail,by simp [eq,route]⟩
    have step := (small_segment jumps edge).1
    have fin := h.finish
    have bd := h.after v (.head _)
    exact .inr ⟨pos,nn,sm,by grind,seg.sublist.subset ym,hi,lim⟩

theorem beta_small (pos : 0 < R) : 0 ≤ beta R ∧ 5*beta R ≤ R := by
  have := beta_eq R
  have := Scales.outside_eq R
  grind

end Orienteering.Discount.Carve.Band.Boundary
