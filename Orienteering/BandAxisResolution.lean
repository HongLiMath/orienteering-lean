import Orienteering.BandAxisSampleSizes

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


def multiplier (s : Choice) := s.units*factor s

theorem units (R : Rat) : (multiplier s:Rat)*tickAt s R = R := by
  rw [multiplier,Rat.natCast_mul,Rat.mul_assoc,normalize,s.exact_mesh]

theorem mesh_bound (pos : 0 < R) :
    12*R ≤ ((stepsize s+1:Nat):Rat)*tickAt s R := by
  have h : multiplier s ≤ level s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have k : 12*multiplier s ≤ stepsize s+1 := by
    unfold stepsize Carve.Scales.subdivisions; omega
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr k)
    (Rat.le_of_lt (radii s pos).1)
  rw [Rat.natCast_mul,Rat.mul_assoc,units] at le
  exact le

theorem radius_bounds (pos : 0 < R) (lb : minor R ≤ β) :
    R ≤ ((stepsize s+1:Nat):Rat)*(131072*(β/2)) ∧
    12*R ≤ ((stepsize s+1:Nat):Rat)*rootRadius (s.mesh R) := by
  obtain ⟨p,l,r,z⟩ := radii s pos
  have b := accuracy s pos
  have h := mesh_bound s pos
  have t : tickAt s R ≤ 131072*(β/2) := by
    have e : β/2*2 = β := Rat.div_mul_cancel (by decide)
    grind
  exact ⟨Rat.le_trans (show R ≤ 12*R by grind) (Rat.le_trans h
    (Rat.mul_le_mul_of_nonneg_left t Rat.natCast_nonneg)),
    Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left l Rat.natCast_nonneg)⟩

theorem broad (pos : 0 < R) :
    4*bandWidth R+50*R ≤ (settingFor breadth (level s) R).width := by
  change _ ≤ ((breadth+1:Nat):Rat)*R
  unfold bandWidth Blocks.widthFor Band.reach breadth crowded
  simp only [Rat.natCast_add,Rat.natCast_mul]
  grind

theorem reach_bound (pos : 0 < R) :
    0 ≤ coverRadius (config s) (s.mesh R) ∧
    4*coverRadius (config s) (s.mesh R)+50*R ≤ (settingFor breadth (level s) R).width := by
  obtain ⟨k₀,m₀⟩ := room s
  obtain ⟨p,l,r,z⟩ := radii s pos
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m₀)
    (Rat.le_of_lt (s.mesh_pos pos))
  have kn := Rat.mul_nonneg (Rat.natCast_nonneg (a := (config s).K))
    (Rat.le_of_lt (s.mesh_pos pos))
  have b := accuracy s pos
  have := minor_eq R
  have wh := broad s pos
  have wide : 200*(125*R) ≤ bandWidth R := by
    have t := Rat.mul_nonneg (Rat.natCast_nonneg (a := crowded))
      (show 0 ≤ 2*(32*(125*R))+3*(125*R) by grind)
    unfold bandWidth Blocks.widthFor Band.reach
    grind
  unfold coverRadius buffer
  unfold tickAt at p l
  grind

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
