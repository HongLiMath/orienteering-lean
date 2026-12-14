import Orienteering.CarveExpense

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d : Nat} {R : Rat} (s : Scales 3 (variationFactor q) E)
    {vs : List V} {finish : V} {i j : Strip.State V} {other : List V}


variable {args : Draft V} {k : Strip.State V} {ls rs : List V}

/-- A short step can be charged in the component immediately to its left.
Its head, rather than its tail, is the starting vertex of the next state. -/
theorem join_at (nd : (ls++rs).Nodup)
    (hit : Strip.Hit I a₀ R (ls++rs) → Strip.Hit I a₀ R ls ∨ Strip.Hit I a₀ R rs)
    (p : FundedStrip I a₀ finish args R ε i k ls)
    (q : FundedStrip I a₀ finish args R ε k j rs) :
    FundedStrip I a₀ finish args R ε i j (ls++rs) := by
  obtain ⟨s₁,k₁,p,c₁,l₁,h₁⟩ := p
  obtain ⟨s₂,k₂,q,c₂,l₂,h₂⟩ := q
  refine ⟨_,_,p.concat q nd,?_,?_,?_⟩
  · rw [List.length_append]; omega
  · rw [List.length_append,Rat.natCast_add,Rat.add_mul]; grind
  intro big
  rw [List.length_append,Rat.natCast_add,Rat.add_mul]
  rcases hit big with pre|post
  · have := h₁ pre; grind
  · have := h₂ post; grind

omit [DecidableEq V] in
theorem split_small (sm : Strip.Small I a₀ R ((ls++[x])++y::rs)) :
    Strip.Small I a₀ R (ls++[x]) ∧ Strip.Small I a₀ R (y::rs) ∧
    Grid.fee I a₀ R x y = 0 := by
  induction ls with
  | nil =>
    change I.d a₀ y - I.d a₀ x ≤ 6*R ∧ Strip.Small I a₀ R (y::rs) at sm
    exact ⟨trivial,sm.2,if_neg (Rat.not_lt.mpr sm.1)⟩
  | cons z ls ih =>
    cases ls with
    | nil =>
      obtain ⟨pre,post,edge⟩ := ih sm.2
      exact ⟨⟨sm.1,pre⟩,post,edge⟩
    | cons w ls =>
      obtain ⟨pre,post,edge⟩ := ih sm.2
      exact ⟨⟨sm.1,pre⟩,post,edge⟩

def Separates (I : Instance V) (a : V) (R : Rat) (vs : List V) :=
  ∃ ls x y rs, vs = (ls++[x])++y::rs ∧
    (∀ w ∈ ls++[x], Strip.leftOf I a x y w) ∧
    (∀ w ∈ y::rs, ¬ Strip.leftOf I a x y w) ∧
    (Strip.Hit I a R vs → Strip.Hit I a R (ls++[x]) ∨ Strip.Hit I a R (y::rs))

end Scales

end Orienteering.Discount.Carve
