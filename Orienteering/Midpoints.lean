import Orienteering.Pieces

/-! A connector is a step with projection gain greater than 6R.
The midpoint test assigns all earlier vertices to one side and
all later ones to the other, without knowing the comparison walk. -/
namespace Orienteering.Strip
open Grid
variable {V : Type} {a x y : V} {xs ys vs : List V} {I : Instance V} {R : Rat}

theorem pairs_join (xs ys : List V) (z : V × V) :
    z ∈ pairs (xs++ys) ↔ z ∈ pairs xs ∨ z ∈ pairs ys ∨ (z.1 ∈ xs ∧ z.2 ∈ ys) := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := z
    simp only [List.cons_append,pairs,List.mem_append,List.mem_map,Prod.mk.injEq,List.mem_cons] at ih ⊢
    grind

def Limited (I : Instance V) (a : V) (R : Rat) (vs : List V) :=
  ∀ z ∈ pairs vs, bad I a z → I.d z.1 z.2 ≤ R

def Hit (I : Instance V) (a : V) (R : Rat) (vs : List V) :=
  ∃ z ∈ pairs vs, bad I a z ∧ I.d z.1 z.2 = R

def Small (I : Instance V) (a : V) (R : Rat) : List V → Prop
  | [] => True
  | [_] => True
  | x::y::ys => I.d a y - I.d a x ≤ 6*R ∧ Small I a R (y::ys)

theorem split_or_small (I : Instance V) (a : V) (R : Rat) (vs : List V) :
    Small I a R vs ∨ ∃ xs x y ys, vs = (xs++[x])++y::ys ∧ 6*R < I.d a y - I.d a x := by
  induction vs with
  | nil => exact .inl trivial
  | cons x vs ih =>
    cases vs with
    | nil => exact .inl trivial
    | cons y ys =>
      by_cases big : 6*R < I.d a y - I.d a x
      · exact .inr ⟨[],x,y,ys,rfl,big⟩
      rcases ih with sm | ⟨ps,u,v,qs,eq,b⟩
      · exact .inl ⟨Rat.not_lt.mp big,sm⟩
      · exact .inr ⟨x::ps,u,v,qs,congrArg (List.cons x) eq,b⟩

theorem limit_left (h : Limited I a R (xs++ys)) : Limited I a R xs :=
  fun z m => h z ((pairs_join _ _ z).mpr (.inl m))

theorem limit_right (h : Limited I a R (xs++ys)) : Limited I a R ys :=
  fun z m => h z ((pairs_join _ _ z).mpr (.inr (.inl m)))

theorem backtrack (pos : 0 ≤ R) (h : Limited I a R vs) {u v : V}
    (m : (u,v) ∈ pairs vs) : I.d a u - I.d a v ≤ R :=
  (projection I (a := a) (x := u) (y := v) pos (h _ m)).1

theorem left_bound (pos : 0 ≤ R) (h : Limited I a R (xs++[x])) {u : V}
    (m : u ∈ xs++[x]) : I.d a u ≤ I.d a x + R := by
  rcases List.mem_append.mp m with m | m
  · have := backtrack pos h ((pairs_join _ _ (u,x)).mpr (.inr (.inr ⟨m,.head _⟩)))
    grind
  · rw [List.mem_singleton.mp m]; grind

theorem right_bound (pos : 0 ≤ R) (h : Limited I a R (y::ys)) {v : V}
    (m : v ∈ y::ys) : I.d a y ≤ I.d a v + R := by
  rcases List.mem_cons.mp m with rfl | m
  · grind
  · have := backtrack pos h (u := y) (v := v)
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,m,rfl⟩)))
    grind

def leftOf (I : Instance V) (a x y z : V) : Prop := 2*I.d a z ≤ I.d a x + I.d a y

theorem midpoint (pos : 0 ≤ R) (h : Limited I a R ((xs++[x])++y::ys))
    (big : 6*R < I.d a y - I.d a x) :
    (∀ z ∈ xs++[x], leftOf I a x y z) ∧ (∀ z ∈ y::ys, ¬leftOf I a x y z) ∧
      (Hit I a R ((xs++[x])++y::ys) → Hit I a R (xs++[x]) ∨ Hit I a R (y::ys)) := by
  have before {u : V} (m : u ∈ xs++[x]) := left_bound pos (limit_left h) m
  have after {v : V} (m : v ∈ y::ys) := right_bound pos (limit_right h) m
  refine ⟨?_,?_,?_⟩
  · intro z m
    have := before m
    unfold leftOf
    grind
  · intro z m
    have := after m
    unfold leftOf
    grind
  · rintro ⟨z,m,b,r⟩
    rcases (pairs_join _ _ z).mp m with l | t | ⟨u,v⟩
    · exact .inl ⟨z,l,b,r⟩
    · exact .inr ⟨z,t,b,r⟩
    · have := before u
      have := after v
      unfold bad at b
      grind

theorem small_bound (pos : 0 ≤ R) (h : Limited I a R vs) (sm : Small I a R vs) :
    along (fee I a R) vs = 0 ∧ along I.d vs ≤ (vs.length : Rat) * (12*R) := by
  induction vs with
  | nil => simp only [along,List.length_nil]; grind
  | cons x vs ih =>
    cases vs with
    | nil => simp only [along,List.length_cons,List.length_nil]; grind
    | cons y ys =>
      have tail : Limited I a R (y::ys) := fun z m => h z (List.mem_append.mpr (.inr m))
      obtain ⟨le,st⟩ := sm
      obtain ⟨zero,upper⟩ := ih tail st
      have edge : (x,y) ∈ pairs (x::y::ys) := List.mem_append.mpr
        (.inl (List.mem_map.mpr ⟨_,.head _,rfl⟩))
      have := (projection I (a := a) (x := x) (y := y) pos (h _ edge)).2
      have bound : I.d x y ≤ 12*R := by grind
      rw [along,fee,if_neg (Rat.not_lt.mpr le),zero,Rat.zero_add,along,List.length_cons,
        Rat.natCast_add,Rat.add_mul]
      exact ⟨rfl,by grind⟩

end Orienteering.Strip
