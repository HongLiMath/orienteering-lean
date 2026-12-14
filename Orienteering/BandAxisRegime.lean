import Orienteering.BandAxisResolution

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


/-- These three choices are all included in the output. A single
choice will work simultaneously for all strips of a comparison. -/
inductive Mode where
  | regular
  | saturated
  | dense

def widthOf (R : Rat) : Mode → Rat
  | .regular | .saturated => minor R
  | .dense => 25*R

def outerBound (R : Rat) : Mode → Rat
  | .regular => medium R
  | .saturated | .dense => 25*R

def radiusOf (R : Rat) : Mode → Rat
  | .regular => 8*medium R
  | .saturated | .dense => 200*R

theorem range (j : Mode) (pos : 0 < R) :
    minor R ≤ widthOf R j ∧ 5*widthOf R j ≤ 125*R ∧
    8*outerBound R j ≤ radiusOf R j ∧ 0 ≤ outerBound R j ∧ outerBound R j ≤ 125*R := by
  obtain ⟨a,b,c⟩ := Calibration.scales pos
  cases j <;> simp only [widthOf,outerBound,radiusOf] <;> grind

theorem valid (j : Mode) (pos : 0 < R) :
    Search.Scales (config s) (s.mesh R) (widthOf R j) (radiusOf R j) (outerBound R j)
      (125*R) := by
  obtain ⟨lo,hi,rn,p,q⟩ := range j pos
  have ge := Rat.le_trans (accuracy s pos) lo
  refine ⟨Rat.le_trans (Rat.le_of_lt (Calibration.scales pos).1) lo,s.mesh_pos pos,
    (room s).1,(room s).2,ge,?_,rn,p,q⟩
  have z := Rat.mul_le_mul_of_nonneg_left (radii s pos).2.2.2
    (Rat.natCast_nonneg (a := (config s).F))
  refine Rat.le_trans ?_ z
  change _ ≤ ((25*s.units:Nat):Rat)*s.mesh R
  rw [Rat.natCast_mul,Rat.mul_assoc,s.exact_mesh]
  grind

theorem window_scale (pos : 0 < R) : 8*s.mesh R < 5*(125*R) := by
  have := (radii s pos).2.2.2
  have := accuracy s pos
  have := minor_eq R
  grind

theorem high (j : Mode) (ne : j ≠ .regular) (R : Rat) :
    outerBound R j = 25*R ∧ radiusOf R j = 200*R := by
  cases j <;> simp_all [outerBound,radiusOf]

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
