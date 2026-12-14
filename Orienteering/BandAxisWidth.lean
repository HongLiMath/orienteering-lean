import Orienteering.BandAxisEnclose

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n}

variable {z₀ : Node V n}

omit [DecidableEq V] in
theorem small_infix (sm : Strip.Small I a R vs) (sub : List.IsInfix xs vs) :
    Strip.Small I a R xs := by
  obtain ⟨l,r,e⟩ := sub
  rw [← e] at sm
  have left : Strip.Small I a R (l ++ xs) := Orienteering.Prefix.small_left sm
  clear sm e
  induction l with
  | nil => exact left
  | cons u ls ih =>
    apply ih
    rw [List.cons_append] at left
    cases eq : ls ++ xs with
    | nil => trivial
    | cons y ys => rw [eq] at left; exact left.2

omit [DecidableEq V] in
theorem limited_infix (lim : Strip.Limited I a R vs) (sub : List.IsInfix xs vs) :
    Strip.Limited I a R xs := by
  obtain ⟨l,r,e⟩ := sub
  rw [← e] at lim
  exact Strip.limit_right (Strip.limit_left lim)

omit [DecidableEq V] in
theorem hull_width (pos : 0 ≤ R) (nn : 0 ≤ W)
    (lim : Strip.Limited I a R (route x y xs))
    (l : (subdivide I n).d z₀ (.inl x) ≤ W+12*R)
    (r : (subdivide I n).d z₀ (.inl y) ≤ W+12*R) :
    ∀ v ∈ route x y xs, I.d x v ≤ 4*W+50*R := by
  have d := (subdivide I n).triangle (.inl x) z₀ (.inl y)
  rw [original,(subdivide I n).symm (.inl x) z₀] at d
  have tri := I.triangle a x y
  intro v m
  have high : I.d a v ≤ I.d a y + R := by
    have eq : route x y xs = (x::xs) ++ [y] := rfl
    rw [eq] at lim m
    exact Strip.left_bound pos lim m
  rcases List.mem_cons.mp m with rfl|m
  · rw [I.diag]; grind
  have step : (x,v) ∈ Grid.pairs (route x y xs) :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,m,rfl⟩))
  have := (Grid.projection I (a := a) (x := x) (y := v) pos (lim _ step)).2
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
