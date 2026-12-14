import Orienteering.CarveWork

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


open Grid Strip Prune.Path
variable {a₀ : V} {R : Rat} {vs : List V}

theorem between (m : (x,y) ∈ pairs vs) :
    ∃ xs, List.IsInfix (route x y xs) vs := by
  induction vs with
  | nil => contradiction
  | cons u vs ih =>
    rcases List.mem_append.mp m with left|tail
    · obtain ⟨v,mv,eq⟩ := List.mem_map.mp left
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨ls,rs,rfl⟩ := List.append_of_mem mv
      exact ⟨ls,[],rs,by simp [route]⟩
    obtain ⟨xs,pre,post,eq⟩ := ih tail
    exact ⟨xs,u::pre,post,by rw [List.cons_append,List.cons_append,eq]⟩

theorem band_small (hp : 0 ≤ R) {b : Rat}
    (band : ∀ z ∈ vs, b-R ≤ I.d a₀ z ∧ I.d a₀ z ≤ b+2*R) :
    Small I a₀ R vs := by
  induction vs with
  | nil => trivial
  | cons u vs ih =>
    cases vs with
    | nil => trivial
    | cons v vs =>
      have := (band _ (.head _)).1
      have := (band _ (.tail _ (.head _))).2
      exact ⟨by grind,ih fun _ m => band _ (.tail _ m)⟩

theorem maximum_band (pos : 0 ≤ R) (lim : Limited I a₀ R (route x y xs))
    (bad : Grid.bad I a₀ (x,y)) (eq : I.d x y = R) :
    Small I a₀ R (route x y xs) ∧ ∀ z ∈ route x y xs, I.d x z ≤ 3*R := by
  have bnd : ∀ z ∈ route x y xs, I.d a₀ x - R ≤ I.d a₀ z ∧ 2*I.d a₀ z ≤ 2*I.d a₀ x+3*R := by
    intro z m
    have l := right_bound pos lim m
    have r := left_bound (xs := x::xs) (x := y) pos lim m
    change 2*(I.d a₀ y-I.d a₀ x) < I.d x y at bad
    grind
  constructor
  · apply band_small (b := I.d a₀ x) pos
    intro z m
    obtain ⟨l,r⟩ := bnd z m
    exact ⟨l,by grind⟩
  intro z m
  have upper := (bnd _ m).2
  rcases List.mem_cons.mp m with h|tail
  · subst z; rw [I.diag]; grind
  have p : (x,z) ∈ pairs (route x y xs) :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,tail,rfl⟩))
  have := (Grid.projection I (a := a₀) (x := x) (y := z) pos (lim _ p)).2
  grind

theorem maximum_window (h : Maximum I a₀ (pairs vs) R) :
    ∃ x y xs, List.IsInfix (route x y xs) vs ∧ Small I a₀ R (route x y xs) ∧
      (∀ z ∈ route x y xs, I.d x z ≤ 3*R) ∧ bad I a₀ (x,y) ∧ I.d x y = R := by
  obtain ⟨⟨x,y⟩,m,b,e⟩ := h.hit
  obtain ⟨xs,sub⟩ := between m
  have lim : Limited I a₀ R (route x y xs) := by
    obtain ⟨pre,post,eq⟩ := sub
    have le := h.bound
    rw [← eq] at le
    exact limit_right (limit_left le)
  have pos := Rat.le_of_lt (Maximum.guessed I h).2
  obtain ⟨small,center⟩ := maximum_band pos lim b e
  exact ⟨x,y,xs,sub,small,center,b,e⟩

theorem reverse_whole (x y : V) (xs : List V) :
    Pieces x y [(x,y)] (steps x y xs) := by
  have h := Pieces.step (Pieces.base (.nil x)) (trail_steps x y xs) (.nil y)
  simpa using h

end Orienteering.Discount.Carve
