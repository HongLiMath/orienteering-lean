import Orienteering.CarvePair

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

namespace Chart
variable (c : Chart V)
theorem offset_diff (cu : c.I.d c.x u ≤ c.B) (cv : c.I.d c.x v ≤ c.B) :
    c.metric.d c.a v - c.metric.d c.a u = c.I.d c.a v - c.I.d c.a u := by
  rw [c.offset cu,c.offset cv]; grind
end Chart

namespace Region
variable (f : Region V)

theorem shifted_diff (cu : f.covered u) (cv : f.covered v) :
    f.J.d f.origin v - f.J.d f.origin u = f.I.d f.origin v - f.I.d f.origin u := by
  rw [f.shifted cu,f.shifted cv]; grind
end Region
open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d slots : Nat} {R : Rat} (s : Scales slots (variationFactor q) E)
    {vs : List V}


omit [DecidableEq V] in
theorem sample_le_max (cap : 1 ≤ slots) : s.samples ≤ s.maximum := by
  have h := s.volume 1 cap
  rwa [Nat.one_mul] at h

omit [DecidableEq V] in
theorem span_bound (cap : 1 ≤ slots) (deep : 32*s.depth ≤ d) (pos : 0 < R)
    (light : AllLight I a₀ R q d vs)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a₀ R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q d R).width) :
    I.d x y ≤ (s.maximum:Rat)*s.mesh R := by
  have sp := sparse_light light sub sm center (subdivisions d)
    (s.room_samples (show s.depth ≤ d by omega)) (g := s.mesh R) (by rw [s.threshold_mesh]; exact Rat.le_refl)
  rw [chain_steps] at sp
  have nn := Rat.le_of_lt (s.mesh_pos pos)
  have h := first_bound sp nn _ (Strip.endpoints (Strip.route_ends ..)).2
  rw [original] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (s.sample_le_max cap)) nn)

end Scales

end Orienteering.Discount.Carve
