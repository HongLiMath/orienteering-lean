import Orienteering.BandPortal

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

/-- Only input distances to the guessed contact z are tested. The
comparison is used to prove that every one of its vertices survives. -/
structure Contact (I : Instance V) (a z : V) (R t c : Rat) (vs : List V) : Prop where
  pos : 0 < R
  nn : 0 ≤ t
  small : 5*t ≤ R
  near : c - 6*R ≤ I.d a z ∧ I.d a z ≤ c + 6*R
  member : z ∈ vs
  clean : Quiet I a t (8*R) c vs
  cap : Strip.Limited I a R vs

theorem Contact.local_pair (h : Contact I a z R t c vs)
    (m : (u,v) ∈ Grid.pairs vs)
    (left : I.d a z - R ≤ I.d a u) (right : I.d a u ≤ I.d a z + R) :
    I.d u v ≤ t ∨ I.d u v ≤ 2*(I.d a v - I.d a u) := by
  by_cases bad : Grid.bad I a (u,v)
  · have := h.near
    have := h.pos
    exact .inl (h.clean.short m bad (by grind) (by grind))
  exact .inr (Rat.not_lt.mp bad)

theorem Contact.nearby (h : Contact I a z R t c vs)
    (m : u ∈ vs) (l : I.d a z-5*t ≤ I.d a u) (r : I.d a u ≤ I.d a z+5*t) :
    I.d z u ≤ 10*t := by
  have := h.small
  have := h.nn
  rcases Orienteering.Prefix.has_order h.member m with eq|f|b
  · rw [eq,I.diag]; grind
  · have := h.local_pair f (by grind) (by grind)
    grind
  have := h.local_pair b (by grind) (by grind)
  rw [I.symm]; grind

theorem Contact.keep_all (h : Contact I a z R t c vs) (m : u ∈ vs) :
    keep I (I.d a) z t u := by
  by_cases eq : close (I.d a) z t u
  · obtain ⟨l,r⟩ := of_decide_eq_true eq
    have := h.nearby m l r
    have := h.nn
    simp [keep,eq]
    grind
  simp [keep,eq]

theorem Contact.sides (h : Contact I a z R t c (xs++z::ys)) :
    (∀ w ∈ xs++[z], I.d a w ≤ I.d a z + t) ∧
    (∀ w ∈ z::ys, I.d a z - t ≤ I.d a w) := by
  have := h.nn
  have := h.pos
  constructor
  · intro w m
    rcases List.mem_append.mp m with m|m
    · have f := (Strip.pairs_join xs (z::ys) (w,z)).mpr (.inr (.inr ⟨m,.head _⟩))
      have bound := Strip.backtrack (Rat.le_of_lt h.pos) h.cap f
      have l := I.triangle a z w
      rw [I.symm z w] at l
      by_cases b : I.d a w ≤ I.d a z
      · grind
      have := h.local_pair f (by grind) (by grind)
      grind
    rw [List.mem_singleton.mp m]; grind
  intro w m
  rcases List.mem_cons.mp m with rfl|m
  · grind
  have f : (z,w) ∈ Grid.pairs (xs++z::ys) :=
    (Strip.pairs_join ..).mpr (.inr (.inl
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,m,rfl⟩)))))
  have := h.local_pair f (by grind) (by grind)
  have := I.triangle a w z
  rw [I.symm w z] at this
  grind

end Orienteering.Discount.Carve.Band.Boundary
