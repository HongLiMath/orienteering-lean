import Orienteering.CarveAccuracy

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}


open Prune.Path Refine Growth.Cuts Growth.Completion.Restricted.Series.Landmarks

def variationFactor (q : Nat) := Landmark.scale index₀ pairQuota * (q+1)

namespace Scales
variable {p E q d : Nat} {R : Rat} (s : Scales p (variationFactor q) E)

def depth := (q+1)*s.units
def subdivisions (d : Nat) := 12*(d+1)

theorem room_samples (deep : s.depth ≤ d) : s.samples+1 ≤ sampleQuota d := by
  have h : 0 < Landmark.scale index₀ pairQuota := by unfold Landmark.scale; omega
  change Landmark.scale index₀ pairQuota * (q+1) * s.units + 1 ≤ sampleQuota d
  rw [Nat.mul_assoc,sampleQuota]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le deep) h

theorem fine_common (deep : s.depth ≤ d) (pos : 0 < R) :
    12*R ≤ ((subdivisions d+1:Nat):Rat)*s.mesh R := by
  have le : s.units ≤ s.depth := by rw [depth,Nat.succ_mul]; omega
  apply s.fine pos
  unfold subdivisions
  omega

theorem threshold_mesh (R : Rat) : threshold q R = (s.samples:Rat)*s.mesh R := by
  rw [s.exact_threshold,variationFactor,Rat.natCast_mul,Rat.mul_assoc]
  rfl

variable {vs : List V} {a₀ : V}

theorem pieces_common [DecidableEq V] (deep : s.depth ≤ d)
    (light : AllLight I a₀ R q d vs) (seg : List.IsInfix (route x y xs) vs)
    (sm : Strip.Small I a₀ R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q d R).width)
    (pos : 0 < R) (lim : Strip.Limited I a₀ R vs) (path : Pieces x y qs (steps x y xs)) :
    let n := subdivisions d
    let es := steps (.inl x) (.inl y) (via n x y xs)
    ∃ ps, Directed (subdivide I n) (s.mesh R) es.length s.samples (.inl x) (.inl y)
      (lifted n qs) es ps :=
  light_directed light seg sm center path (Rat.le_of_lt pos) lim (Rat.le_of_lt (s.mesh_pos pos))
    (s.fine_common deep pos) (s.room_samples deep) (by rw [s.threshold_mesh]; exact Rat.le_refl)

theorem window [DecidableEq V] (deep : s.depth ≤ d) (ep : 0 < E)
    (light : AllLight I a₀ R q d vs) (seg : List.IsInfix (route x y xs) vs)
    (sm : Strip.Small I a₀ R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q d R).width)
    (pos : 0 < R) (lim : Strip.Limited I a₀ R vs) (path : Pieces x y qs (steps x y xs))
    (count : 2*qs.length+1 ≤ p) :
    let n := subdivisions d
    let J := subdivide I n
    let es := steps (.inl x) (.inl y) (via n x y xs)
    ∃ w ∈ proposals J s.maximum,
      Valid J (s.mesh R) (tolerance E R) (s.limit R) s.D s.H es.length s.maximum
        (.inl x) (.inl y) (lifted n qs) es w ∧
      total (metric J) w.links ≤ tolerance E R := by
  obtain ⟨ps,t⟩ := s.pieces_common deep light seg sm center pos lim path
  have amount : 2*(lifted (subdivisions d) qs).length+1 ≤ p := by
    rw [lifted,List.length_map]; exact count
  have diam : 4*radius s.D s.H (s.mesh R)+16*s.mesh R ≤ s.limit R :=
    by rw [s.geometry]; exact Rat.le_refl
  obtain ⟨w,m,valid,bill⟩ := t.proposal (s.volume _ amount) s.fits s.pos
    (Rat.le_of_lt (s.mesh_pos pos)) diam (s.limit_nn pos) (s.capacity pos ep)
  exact ⟨w,m,valid,s.price pos ep amount bill⟩

end Scales

end Orienteering.Discount.Carve
