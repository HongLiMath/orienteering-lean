import Orienteering.BandAxisPeak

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

def requestCount := 2*crowded+1
def reciprocal := 1073741824*many
def breadth := 1000000*(crowded+1)
def bandWidth (R : Rat) := 200*(125*R)+4*Blocks.widthFor (125*R) crowded
abbrev Choice := Carve.Scales requestCount (Carve.variationFactor breadth) reciprocal

def choice : Choice := Carve.scales _ _ _

theorem enough : 3 ≤ requestCount := by decide
theorem ep : 0 < reciprocal := by decide
theorem wp : 0 < many := by decide
theorem tp : 0 < Carve.variationFactor breadth := by
  apply Nat.mul_pos _ (Nat.succ_pos _)
  unfold Landmark.scale
  omega

variable (s : Choice)
def primary := s.samples*32
def first := Blocks.firstSize s.maximum many (primary s)
def factor := Search.depth (first s) s.diameter (many*Blocks.amount s)
def secondary := s.samples*factor s
def config := Blocks.params s many (first s)
  (Blocks.secondSize s.maximum many (secondary s)) (25*s.units)
def level := (breadth+1)*(s.units*factor s)
def stepsize := Carve.Scales.subdivisions (level s)
def charge (R : Rat) := (Blocks.amount s:Rat)*s.mesh R

theorem first_min : 2 ≤ (config s).M := by
  change 2 ≤ Blocks.firstSize _ _ _
  unfold Blocks.firstSize
  omega

theorem factor_min : 32 ≤ factor s := Nat.le_add_left _ _

theorem room : 3 ≤ (config s).K ∧ (config s).K ≤ (config s).C := by
  obtain ⟨l,r⟩ := Blocks.diameter_bound s ep
  exact ⟨l,Nat.le_trans r (Nat.le_mul_of_pos_left _ wp)⟩

theorem total_charge (R : Rat) :
    (many:Rat)*charge s R = ((config s).C:Rat)*s.mesh R := by
  change _ = ((many*Blocks.amount s:Nat):Rat)*_
  rw [Rat.natCast_mul,Rat.mul_assoc]; rfl

theorem accuracy (pos : 0 < R) :
    ((config s).C:Rat)*s.mesh R ≤ minor R := by
  have l : 1073741824*(config s).C ≤ s.units := by
    change 1073741824*(many*(s.units/reciprocal)) ≤ s.units
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr l)
    (Rat.le_of_lt (s.mesh_pos pos))
  rw [Rat.natCast_mul,s.exact_mesh] at r
  have eq := minor_eq R
  grind

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
