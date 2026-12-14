import Orienteering.CarveNetChange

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


theorem Pad.upper (p : Pad V) (I : Instance V) (x y : V) :
    (p.metric I).d x y ≤ I.d x y + 2*p.amount := by
  have := p.nn
  have := I.nonneg x y
  change p.cost I x y ≤ _
  unfold Pad.cost Pad.extra
  split
  · grind
  split <;> split <;> grind

theorem Region.upper (f : Region V) (x y : V) :
    f.J.d x y ≤ f.I.d (f.image x) (f.image y) + 2*f.gap := by
  rw [f.cost]
  apply Rat.le_trans (f.post.upper _ _ _)
  have := f.pos
  simp only [Region.post]
  split <;> grind

open Growth.Completion.Restricted.Series.Landmarks

def clip (I : Instance V) (a x : V) (q : Nat) (R : Rat) : Chart V :=
  let B := threshold q R + R
  ⟨I,a,x,if 0 ≤ B then B else 0,by split; assumption; exact Rat.le_refl⟩

def spanUnits (q : Nat) := 3*(variationFactor q+1)+20

omit [DecidableEq V] in
theorem threshold_units (q : Nat) (R : Rat) :
    threshold q R = (variationFactor q:Rat)*R := by
  rw [variationFactor,Rat.natCast_mul,Rat.mul_assoc]; rfl

omit [DecidableEq V] in
theorem clip_eq (I : Instance V) (a x : V) (q : Nat) {R : Rat} (pos : 0 < R) :
    (clip I a x q R).B = threshold q R+R := by
  have le : 0 ≤ threshold q R := by
    rw [threshold_units]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt pos)
  simp only [clip,if_pos (show 0 ≤ threshold q R+R by grind)]

namespace Scales
variable {E q d slots : Nat} {R : Rat} (s : Scales slots (variationFactor q) E)
    {vs : List V}

theorem mesh_le (pos : 0 < R) : s.mesh R ≤ R := by
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (show 1 ≤ s.units from s.up)) (Rat.le_of_lt (s.mesh_pos pos))
  change 1*s.mesh R ≤ _ at le
  rwa [Rat.one_mul,s.exact_mesh] at le

theorem spacing_le (deep : 32*s.depth ≤ d) (pos : 0 < R) :
    spacing q d R ≤ R ∧ s.spacing₂ R ≤ R := by
  obtain ⟨_,le,_⟩ := s.two_scales deep pos
  have := s.spacing₂_eq R
  have := s.mesh_le pos
  grind

omit [DecidableEq V] in
theorem radius_le (ep : 0 < E) (deep : 32*s.depth ≤ d) (pos : 0 < R)
    (I : Instance V) (a x : V) (S : List V) :
    (s.localMetric I a x S d R).gap ≤ 10*R := by
  obtain ⟨l,u⟩ := s.spacing_le deep pos
  have := s.mesh_le pos
  have := Rat.le_trans (s.diameter_le ep pos) (small_fee ep pos)
  simp only [localMetric,wideGap]
  split <;> grind

theorem diameter_calc {T : Nat} {w b d : Rat} (bound : w ≤ 3*b) (fee : d ≤ 10*R)
    (eq : b = (T:Rat)*R + R) : w + 2*d ≤ ((3*(T+1)+20:Nat):Rat)*R := by
  simp only [Rat.natCast_add,Rat.natCast_mul]
  grind

theorem local_diameter (ep : 0 < E) (deep : 32*s.depth ≤ d) (pos : 0 < R)
    (I : Instance V) (a x : V) (S : List V) (u v : V) :
    (s.localMetric (clip I a x q R).metric a x S d R).J.d u v ≤ (spanUnits q:Rat)*R := by
  let c := clip I a x q R
  let f := s.localMetric c.metric a x S d R
  apply Rat.le_trans (f.upper u v)
  have bound : f.I.d (f.image u) (f.image v) ≤ 3*c.B := c.diameter _ _
  have fee : f.gap ≤ 10*R := s.radius_le ep deep pos _ _ _ _
  have eq : c.B = (variationFactor q:Rat)*R + R := by rw [← threshold_units]; exact clip_eq _ _ _ _ pos
  exact diameter_calc bound fee eq

end Scales

end Orienteering.Discount.Carve
