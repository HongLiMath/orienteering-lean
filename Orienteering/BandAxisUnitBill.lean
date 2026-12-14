import Orienteering.BandAxisNoCharge

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Blocks
open Carve
variable {E p T L W q h k k' : Nat} {s : Carve.Scales p T E}
  {c : Parameters} {R B₀ : Rat} {xs ys : List V} {F : Nat}


def amount (s : Carve.Scales p T E) := s.units / E

def params (s : Carve.Scales p T E) (W M U F : Nat) : Parameters :=
  ⟨M,U,s.D,s.H,s.diameter,W*amount s,F⟩

theorem by_units (s : Carve.Scales p T E) (ep : 0 < E) {u : Nat}
    (cost : E*u ≤ s.units) : u ≤ amount s :=
  (Nat.le_div_iff_mul_le ep).mpr (by rw [Nat.mul_comm]; exact cost)

theorem room_cap (s : Carve.Scales p T E) (ep : 0 < E) :
    s.cap*s.diameter ≤ amount s := by_units s ep s.cap_budget

theorem diameter_bound (s : Carve.Scales p T E) (ep : 0 < E) :
    3 ≤ s.diameter ∧ s.diameter ≤ amount s := by
  have cap := Nat.mul_pos s.yp s.positive
  exact ⟨by unfold Carve.Scales.diameter; omega,
    Nat.le_trans (Nat.le_mul_of_pos_left _ cap) (room_cap s ep)⟩

theorem max_charge (s : Carve.Scales p T E) (ep : 0 < E) (pos : 0 < R) :
    (amount s:Rat)*s.mesh R ≤ Carve.Scales.tolerance E R :=
  s.convert pos ep (Nat.mul_div_le s.units E)

omit [DecidableEq V] in
theorem per_window (s : Carve.Scales p T E) (ep : 0 < E) (pos : 0 < R)
    (cnt : n ≤ p)
    (bill : Carve.Paid I es s.maximum n s.D s.cap (s.mesh R)
      (Carve.radius s.D s.H (s.mesh R))) :
    total (metric I) es ≤ (amount s:Rat)*s.mesh R := by
  obtain ⟨u,v,left,right,le⟩ := bill
  have bound := by_units s ep (s.pay cnt left right)
  have w := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bound)
    (Rat.le_of_lt (s.mesh_pos pos))
  refine Rat.le_trans le (Rat.le_trans ?_ w)
  simp only [Carve.Scales.extent,Carve.radius,Rat.natCast_mul,Rat.natCast_add]
  grind

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
