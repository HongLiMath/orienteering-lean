import Orienteering.BandSearchSetup

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

variable {C : Nat}

def depth (M K C : Nat) := scale M (4*Carve.cash (budget M K C) K) + 32

def sampleTime (M K C : Nat) (g : Rat) := g/(depth M K C : Rat)

def rootRadius (g : Rat) := g/32

theorem sample_eq (M K C : Nat) (g : Rat) :
    (depth M K C:Rat)*sampleTime M K C g = g := by
  rw [sampleTime,Rat.mul_comm]
  have h : 0 < depth M K C := by unfold depth; omega
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr h))

theorem spacing (M : Nat) (gp : 0 < g) (k : 3 ≤ K) (c : K ≤ C) :
    let t := sampleTime M K C g
    let rad := rootRadius g
    let κ := (K:Rat)*g
    let α := (C:Rat)*g
    0 < t ∧ 0 ≤ rad ∧ 0 < α ∧ κ ≤ α ∧
    2*g+4*t+2*(rad+t)+4*(rad+t) ≤ κ ∧
    g ≤ 2*g-2*(rad+t)-4*(rad+t) ∧
    (scale M (4*Carve.cash (budget M K C) K):Rat)*t ≤ α := by
  have h := sample_eq M K C g
  have tp : 0 < sampleTime M K C g := by
    apply Rat.not_le.mp
    intro bad
    have le := Rat.mul_le_mul_of_nonneg_left bad (Rat.natCast_nonneg (a := depth M K C))
    rw [h,Rat.mul_zero] at le
    exact Rat.not_le.mpr gp le
  have nn := Rat.mul_nonneg (Rat.natCast_nonneg
    (a := scale M (4*Carve.cash (budget M K C) K))) (Rat.le_of_lt tp)
  have km := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr k) (Rat.le_of_lt gp)
  have cm := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr c) (Rat.le_of_lt gp)
  have eq : rootRadius g * 32 = g := Rat.div_mul_cancel (by decide)
  rw [depth,Rat.natCast_add,Rat.add_mul] at h
  dsimp only
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
