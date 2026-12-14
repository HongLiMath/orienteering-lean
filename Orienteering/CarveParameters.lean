import Orienteering.CarveSetup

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
variable {E q d slots : Nat} {R : Rat} (s : Scales slots (variationFactor q) E)
    {vs : List V}

def localMetric (I : Instance V) (a x : V) (S : List V) (d : Nat) (R : Rat) : Region V :=
  let h := wideGap (s.mesh R) (spacing q d R) (s.spacing₂ R) (s.limit R)
  ⟨I,a,x,S,spacing q d R,if 0 ≤ h then h else 0,by split; assumption; exact Rat.le_refl⟩

omit [DecidableEq V] in
theorem protection (deep : 32*s.depth ≤ d) (pos : 0 < R) (I : Instance V) (a x : V) (S : List V) :
    let f := s.localMetric I a x S d R
    4*s.mesh R < f.gap ∧ s.mesh R + 2*f.t < f.gap ∧ s.spacing₂ R + f.t + s.limit R < f.gap := by
  obtain ⟨nn,le,_⟩ := s.two_scales deep pos
  obtain ⟨hp,rest⟩ := room_gap (s.mesh_pos pos) nn (Rat.le_trans nn le) (s.limit_nn pos)
  simp only [localMetric,if_pos hp]
  exact rest

def budget := stockUnits s.maximum s.units
def cfg (R : Rat) (f : Region V) := stock (s.mesh R) f.base s.budget s.diameter

def allowance (R : Rat) := (cash s.budget s.diameter:Rat)*s.mesh R

theorem small_fee (ep : 0 < E) (pos : 0 < R) : tolerance E R ≤ R := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr ep)
  rw [tolerance,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr ep))]
  have le := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (show 1 ≤ E from ep)) (Rat.le_of_lt pos)
  change R*1 ≤ R*(E:Rat) at le
  rwa [Rat.mul_one] at le

theorem scale_nonzero : 0 < s.cap := Nat.mul_pos s.yp s.positive

theorem diameter_le (ep : 0 < E) (pos : 0 < R) :
    s.limit R ≤ tolerance E R := by
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (show 1 ≤ s.cap from s.scale_nonzero)) (s.limit_nn pos)
  change 1*s.limit R ≤ _ at le
  rw [Rat.one_mul] at le
  exact Rat.le_trans le (s.capacity pos ep)

end Scales

end Orienteering.Discount.Carve
