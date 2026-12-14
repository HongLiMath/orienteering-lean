import Orienteering.BandEdges

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

variable {B U : Rat} {pre post : List V}

theorem order_outside (nn : 0 ≤ R) (lim : Strip.Limited I a R (pre++xs++post))
    (low : ∀ w ∈ pre, ¬(B ≤ I.d a w ∧ I.d a w ≤ U))
    (high : ∀ w ∈ post, ¬(B ≤ I.d a w ∧ I.d a w ≤ U))
    (m : u ∈ xs) (l : B+R ≤ I.d a u) (h : I.d a u + R ≤ U) :
    (∀ w ∈ pre, I.d a w < B) ∧ (∀ w ∈ post, U < I.d a w) := by
  constructor
  · intro w f
    have r := Strip.backtrack nn (Strip.limit_left lim)
      ((Strip.pairs_join pre xs (w,u)).mpr (.inr (.inr ⟨f,m⟩)))
    have := low w f
    grind
  intro w f
  have r := Strip.backtrack nn lim
    ((Strip.pairs_join (pre++xs) post (u,w)).mpr
      (.inr (.inr ⟨List.mem_append.mpr (.inr m),f⟩)))
  have := high w f
  grind

theorem Quiet.short (clean : Quiet I a t H B vs) (m : (x,y) ∈ Grid.pairs vs)
    (bad : Grid.bad I a (x,y)) (left : B-H < I.d a x) (right : I.d a x < B+H) :
    I.d x y ≤ t := by
  apply Rat.not_lt.mp
  intro h
  rcases clean (x,y) (significant_iff.mpr ⟨m,bad,h⟩) with l|r
  · exact Rat.not_le.mpr left l
  exact Rat.not_le.mpr right r

/-- Every vertex of the middle piece on the wrong side of the left
boundary lies in the t-ball of its first vertex. -/
theorem left_ball (nn : 0 ≤ R) (lim : Strip.Limited I a R (route x y xs))
    (room : R < H) (clean : Quiet I a t H B (route x y xs))
    (px : B ≤ I.d a x) (m : z ∈ route x y xs) (low : I.d a z < B) :
    I.d x z ≤ t := by
  rcases List.mem_cons.mp m with rfl|m
  · grind
  have p : (x,z) ∈ Grid.pairs (route x y xs) :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩))
  have b := Strip.backtrack nn lim p
  have n := I.nonneg x z
  exact clean.short p (by unfold Grid.bad; grind) (by grind) (by grind)

theorem right_ball (nn : 0 ≤ R) (lim : Strip.Limited I a R (route x y xs))
    (room : R < H) (clean : Quiet I a t H U (route x y xs))
    (py : I.d a y ≤ U) (m : z ∈ route x y xs) (high : U < I.d a z) :
    I.d z y ≤ t := by
  rcases List.mem_append.mp (show z ∈ (x::xs)++[y] from m) with m|m
  · have p : (z,y) ∈ Grid.pairs (route x y xs) :=
      (Strip.pairs_join (x::xs) [y] (z,y)).mpr (.inr (.inr ⟨m,.head _⟩))
    have b := Strip.backtrack nn lim p
    have n := I.nonneg z y
    exact clean.short p (by unfold Grid.bad; grind) (by grind) (by grind)
  rw [List.mem_singleton.mp m] at high
  grind

theorem Quiet.sub (cl : Quiet I a t H B vs) (i : List.IsInfix xs vs) : Quiet I a t H B xs := by
  intro g m
  obtain ⟨mem,bad,big⟩ := significant_iff.mp m
  obtain ⟨l,r,rfl⟩ := i
  exact cl g (significant_iff.mpr ⟨(Strip.pairs_join ..).mpr
    (.inl ((Strip.pairs_join ..).mpr (.inr (.inl mem)))),bad,big⟩)

end Orienteering.Discount.Carve.Band
