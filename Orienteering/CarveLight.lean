import Orienteering.CarveLift

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


open Prune.Path Refine Growth.Cuts Growth.Completion.Restricted.Series.Landmarks
variable {q d : Nat} {R : Rat} {a₀ : V} {vs : List V}
  (light : AllLight I a₀ R q d vs) (seg : List.IsInfix (route x y xs) vs)
  (sm : Strip.Small I a₀ R (route x y xs))
  (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q d R).width)


theorem along_more (I : Instance V) (x : V) (xs : List V) :
    Strip.along I.d xs ≤ Strip.along I.d (x::xs) := by
  cases xs with
  | nil => exact Rat.le_refl
  | cons u us =>
    conv => rhs; rw [Strip.along]
    have := I.nonneg x u; grind

include light seg sm center in
theorem sparse_light (n : Nat) (cap : K+1 ≤ sampleQuota d) (cost : threshold q R ≤ (K:Rat)*g) :
    Sparse (subdivide I n) g K (chain (.inl x) (steps (.inl x) (.inl y) (via n x y xs))) := by
  rw [chain_steps,route,← expand_via]
  intro ys m len
  cases m with
  | @cons ys _ _ sub =>
    have lt := light.subdivision seg sm center sub (Nat.le_trans len cap)
    have := along_more (subdivide I n) (.inl x) ys
    grind
  | cons₂ _ sub =>
    rw [List.length_cons] at len
    have := light.subdivision seg sm center sub (by omega)
    grind

include seg sm in
theorem tiny_light (pos : 0 ≤ R) (lim : Strip.Limited I a₀ R vs)
    (fine : 12*R ≤ ((n+1:Nat):Rat)*g) :
    Tiny (subdivide I n) g (steps (.inl x) (.inl y) (via n x y xs)) := by
  have sub : Strip.Limited I a₀ R (route x y xs) := by
    obtain ⟨ls,rs,eq⟩ := seg
    rw [← eq] at lim
    exact Strip.limit_right (Strip.limit_left lim)
  apply fine_tiny
  rw [← expand_via]
  exact expand_fine (strip_fine pos sub sm fine)

include light seg sm center in
theorem light_directed [DecidableEq V] (p : Pieces x y qs (steps x y xs))
    (pos : 0 ≤ R) (lim : Strip.Limited I a₀ R vs)
    (gp : 0 ≤ g) (fine : 12*R ≤ ((n+1:Nat):Rat)*g)
    (cap : K+1 ≤ sampleQuota d) (cost : threshold q R ≤ (K:Rat)*g) :
    let es := steps (.inl x) (.inl y) (via n x y xs)
    ∃ ps, Directed (subdivide I n) g es.length K (.inl x) (.inl y) (lifted n qs) es ps :=
  directed gp (via_path n p) (tiny_light seg sm pos lim fine)
    (sparse_light light seg sm center n cap cost) (Nat.le_refl _)

end Orienteering.Discount.Carve
