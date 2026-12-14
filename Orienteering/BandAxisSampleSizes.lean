import Orienteering.BandAxisTuning

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Calibration
open Carve RouteTable Subdivision
variable {b : V} {R R' γ ε fee : Rat} {c : Parameters} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}
  {area : Area I a R} {lo hi : Strip.State V} {o : List V}

open Series.Landmarks
open Carve.Band.Boundary
variable (s : Choice)


theorem deep : s.depth ≤ level s := by
  have large : 0 < factor s := Nat.lt_of_lt_of_le (by decide) (factor_min s)
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ large)

theorem capacities :
    s.samples+1 ≤ sampleQuota (level s) ∧ primary s+1 ≤ sampleQuota (level s) ∧
    secondary s+1 ≤ sampleQuota (level s) := by
  have pos : 0 < Landmark.scale index₀ pairQuota := by unfold Landmark.scale; omega
  have h : secondary s+1 ≤ sampleQuota (level s) := by
    change Landmark.scale index₀ pairQuota*(breadth+1)*s.units*factor s+1 ≤ _
    rw [Nat.mul_assoc,Nat.mul_assoc,sampleQuota]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pos
  exact ⟨s.room_samples (deep s),Nat.le_trans (Nat.succ_le_succ
    (Nat.mul_le_mul_left s.samples (factor_min s))) h,h⟩

def tickAt (R : Rat) :=
  sampleTime (config s).M (config s).K (config s).C (s.mesh R)

theorem normalize (R : Rat) : (factor s:Rat)*tickAt s R = s.mesh R :=
  sample_eq _ _ _ _

theorem radii (pos : 0 < R) :
    0 < tickAt s R ∧ tickAt s R ≤ rootRadius (s.mesh R) ∧
    rootRadius (s.mesh R) ≤ s.mesh R ∧ s.mesh R ≤ ((config s).C:Rat)*s.mesh R := by
  obtain ⟨h,t⟩ := room s
  have gp := s.mesh_pos pos
  obtain ⟨tp,_,_,_,_,_,_⟩ := Search.spacing (config s).M gp h t
  change 0 < tickAt s R at tp
  have j := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (factor_min s))
    (Rat.le_of_lt tp)
  rw [normalize] at j
  have eq : rootRadius (s.mesh R) * 32 = s.mesh R := Rat.div_mul_cancel (by decide)
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_trans h t))
    (Rat.le_of_lt gp)
  grind

theorem threshold_eq (R : Rat) :
    threshold breadth R = (secondary s:Rat)*tickAt s R ∧
    threshold breadth R = (primary s:Rat)*rootRadius (s.mesh R) := by
  have eq : (32:Rat) * rootRadius (s.mesh R) = s.mesh R := by
    rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
  rw [s.threshold_mesh,primary,secondary,Rat.natCast_mul,Rat.natCast_mul,
    Rat.mul_assoc,normalize,Rat.mul_assoc,show ((32:Nat):Rat) = 32 from rfl,eq]
  exact ⟨rfl,rfl⟩

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
