import Orienteering.CarveScales
import Orienteering.CarveProposal

namespace Orienteering.Discount.Carve

namespace Scales
variable {p T E : Nat} (s : Scales p T E) {R : Rat}

def mesh (R : Rat) := R / (s.units:Rat)
def limit (R : Rat) := (s.diameter:Rat)*s.mesh R
def tolerance (E : Nat) (R : Rat) := R / (E:Rat)

theorem exact_mesh (R : Rat) : (s.units:Rat)*s.mesh R = R := by
  rw [mesh,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr s.up))

theorem mesh_pos (pos : 0 < R) : 0 < s.mesh R := by
  apply Rat.not_le.mp
  intro le
  have h := Rat.mul_le_mul_of_nonneg_left le (Rat.natCast_nonneg (a := s.units))
  rw [s.exact_mesh,Rat.mul_zero] at h
  exact Rat.not_le.mpr pos h

theorem limit_nn (pos : 0 < R) : 0 ≤ s.limit R :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (s.mesh_pos pos))

theorem geometry (R : Rat) :
    4*radius s.D s.H (s.mesh R)+16*s.mesh R = s.limit R := by
  simp only [limit,diameter,extent,radius,Rat.natCast_mul,Rat.natCast_add]
  grind

theorem convert (pos : 0 < R) (ep : 0 < E) {x : Nat} (le : E*x ≤ s.units) :
    (x:Rat)*s.mesh R ≤ tolerance E R := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr ep)
  rw [tolerance,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr ep))]
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le)
    (Rat.le_of_lt (s.mesh_pos pos))
  rw [s.exact_mesh,Rat.natCast_mul] at h
  rw [Rat.mul_comm _ (E:Rat),← Rat.mul_assoc]
  exact h

theorem capacity (pos : 0 < R) (ep : 0 < E) :
    (s.cap:Rat)*s.limit R ≤ tolerance E R := by
  rw [limit,← Rat.mul_assoc,← Rat.natCast_mul]
  exact s.convert pos ep s.cap_budget

theorem price {V : Type} {I : Instance V} {es : List (V × V)} {m : Nat}
    (pos : 0 < R) (ep : 0 < E) (mp : m ≤ p)
    (bill : Paid I es s.maximum m s.D s.cap (s.mesh R) (radius s.D s.H (s.mesh R))) :
    DP.total (metric I) es ≤ tolerance E R := by
  obtain ⟨u,v,left,right,le⟩ := bill
  apply Rat.le_trans le
  apply Rat.le_trans _ (s.convert pos ep (s.pay mp left right))
  simp only [extent,radius,Rat.natCast_mul,Rat.natCast_add]
  grind

theorem exact_threshold (R : Rat) : (s.samples:Rat)*s.mesh R = (T:Rat)*R := by
  rw [samples,Rat.natCast_mul,Rat.mul_assoc,s.exact_mesh]

theorem fine {n : Nat} (pos : 0 < R) (le : 12*s.units ≤ n+1) :
    12*R ≤ ((n+1:Nat):Rat)*s.mesh R := by
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le)
    (Rat.le_of_lt (s.mesh_pos pos))
  rw [Rat.natCast_mul,Rat.mul_assoc,s.exact_mesh] at h
  exact h

theorem total_direct (R : Rat) :
    (s.maximum:Rat)*(2*s.mesh R) = 2*((p*T:Nat):Rat)*R := by
  rw [maximum,Rat.natCast_mul]
  have := s.exact_mesh R
  grind

end Scales

end Orienteering.Discount.Carve
