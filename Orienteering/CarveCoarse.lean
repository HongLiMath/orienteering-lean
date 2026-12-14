import Orienteering.CarveSites

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


open Prune.Path Refine Growth.Cuts Growth.Completion.Restricted.Series.Landmarks
namespace Scales
variable {p E q d : Nat} {R : Rat} (s : Scales p (variationFactor q) E)
    {vs : List V} {a₀ : V}

def spacing₂ (R : Rat) := s.mesh R / 32
def width₂ (d : Nat) (R : Rat) := s.spacing₂ R + spacing q d R

theorem spacing₂_eq (R : Rat) : 32*s.spacing₂ R = s.mesh R := by
  rw [spacing₂,Rat.mul_comm,Rat.div_mul_cancel (by decide : (32:Rat) ≠ 0)]

theorem two_scales (deep : 32*s.depth ≤ d) (pos : 0 < R) :
    0 ≤ spacing q d R ∧ spacing q d R ≤ s.spacing₂ R ∧
    12*R ≤ ((subdivisions d+1:Nat):Rat)*s.spacing₂ R := by
  obtain ⟨nn,fine,_⟩ := samples_fit q d pos
  have eq : ((32*s.depth:Nat):Rat)*s.spacing₂ R = (settingFor q d R).width := by
    rw [depth,Rat.natCast_mul,Rat.natCast_mul,show ((32:Nat):Rat) = 32 by rfl,
      Rat.mul_comm (32:Rat),Rat.mul_assoc (_*_),s.spacing₂_eq,Rat.mul_assoc,s.exact_mesh]
    rfl
  have pp : 0 ≤ s.spacing₂ R := by
    have := s.spacing₂_eq R
    have := s.mesh_pos pos
    grind
  have upper : spacing q d R ≤ s.spacing₂ R := by
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (Nat.le_trans deep (Nat.le_succ _))) pp
    rw [eq] at le
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.succ_pos d))
    rw [spacing_eq]
    exact le
  exact ⟨nn,upper,Rat.le_trans fine (Rat.mul_le_mul_of_nonneg_left upper Rat.natCast_nonneg)⟩

theorem coarse_count (deep : 32*s.depth ≤ d) :
    32*s.samples ≤ sampleQuota d := by
  change 32*(Landmark.scale index₀ pairQuota*(q+1)*s.units) ≤ _
  rw [Nat.mul_assoc _ (q+1),Nat.mul_left_comm 32,sampleQuota]
  exact Nat.mul_le_mul_left _ (Nat.le_trans deep (Nat.le_succ _))

theorem radius_budget (deep : 32*s.depth ≤ d) (pos : 0 < R) :
    s.mesh R ≤ 2*s.mesh R - 2*s.width₂ d R - 4*s.width₂ d R ∧
    2*s.mesh R + 4*spacing q d R + 2*s.width₂ d R + 4*s.width₂ d R ≤ s.limit R := by
  obtain ⟨nn,le,_⟩ := s.two_scales deep pos
  have := s.spacing₂_eq R
  have := s.mesh_pos pos
  have h : 0 ≤ radius s.D s.H (s.mesh R) :=
    Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  rw [← s.geometry]
  unfold width₂
  grind

theorem nets (deep : 32*s.depth ≤ d) (light : AllLight I a₀ R q d vs)
    (seg : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a₀ R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q d R).width)
    (pos : 0 < R) (lim : Strip.Limited I a₀ R vs) :
    let n := subdivisions d
    ∃ S ∈ Refine.samples I n (sampleQuota d), ∃ P ∈ Refine.samples I n (32*s.samples),
      Nets (subdivide I n) (spacing q d R) (s.spacing₂ R)
        (route (.inl x) (.inl y) (via n x y xs)) S P := by
  obtain ⟨nn,le,fine⟩ := s.two_scales deep pos
  have enough : threshold q R ≤ ((32*s.samples:Nat):Rat)*s.spacing₂ R := by
    rw [s.threshold_mesh,Rat.natCast_mul,Rat.mul_comm ((32:Nat):Rat),Rat.mul_assoc]
    change _ ≤ (s.samples:Rat)*(32*s.spacing₂ R)
    rw [s.spacing₂_eq]
    exact Rat.le_refl
  obtain ⟨S,ms,ss,c,cov⟩ := light.cover x y xs seg sm center
  obtain ⟨P,mp,sp,_,roots⟩ := light.another_scale seg sm center (Rat.le_of_lt pos) lim
    (Rat.le_trans nn le) fine (s.coarse_count deep) enough
  refine ⟨S,ms,P,mp,?_⟩
  rw [route,← expand_via]
  exact ⟨nn,ss.subset,sp.subset,c,cov,roots⟩

end Scales

end Orienteering.Discount.Carve
