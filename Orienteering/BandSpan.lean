import Orienteering.BandTransport
import Orienteering.CarveTransfer

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks

theorem used {slots q E : Nat} (s : Scales slots (variationFactor q) E)
    (pos : 0 < R) (count : qs.length ≤ slots) (sizes : ∀ z ∈ qs, I.d z.1 z.2 ≤ R) :
    Transport.span I qs ≤ (s.maximum:Rat)*s.mesh R := by
  have le : 1 ≤ variationFactor q :=
    Nat.mul_pos (show 0 < Landmark.scale index₀ pairQuota by unfold Landmark.scale; omega)
      (Nat.succ_pos _)
  have fit : qs.length*s.units ≤ s.maximum := by
    apply Nat.mul_le_mul_right
    exact Nat.le_trans count (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ le))
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr fit)
    (Rat.le_of_lt (s.mesh_pos pos))
  rw [Rat.natCast_mul,Rat.mul_assoc,s.exact_mesh] at h
  exact Rat.le_trans (list_price qs (fun z => I.d z.1 z.2) sizes) h

end Orienteering.Discount.Carve.Band
