import Orienteering.BandAxisRates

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


def target (R ε : Rat) := R/4 + ε + 3*(R/128)

theorem rebate {span : Rat} (pos : 0 < R) (le : α ≤ minor R)
    (hit : R ≤ span) :
    target R (24*(8*medium R)+27*α) ≤ 7*(span/16) := by
  have := minor_eq R
  have := medium_eq R
  have e : R/4*4 = R := Rat.div_mul_cancel (by decide)
  have f : R/128*128 = R := Rat.div_mul_cancel (by decide)
  have full : span/16*16 = span := Rat.div_mul_cancel (by decide)
  unfold target
  grind

theorem raised {span : Rat} (pos : 0 < R) (le : α ≤ minor R)
    (hit : (many:Rat)*medium R ≤ span) :
    target R (24*(200*R)+27*α) ≤ 7*(span/16) := by
  have := minor_eq R
  have := medium_eq R
  have e : R/4*4 = R := Rat.div_mul_cancel (by decide)
  have f : R/128*128 = R := Rat.div_mul_cancel (by decide)
  have full : span/16*16 = span := Rat.div_mul_cancel (by decide)
  unfold many at hit
  unfold target
  grind

theorem surplus {span : Rat} (pos : 0 < R) (le : α ≤ minor R) (nn : 0 ≤ α)
    (hit : (crowded:Rat)*minor R ≤ span) :
    0 ≤ target R (24*(200*R)+27*α) ∧
    4040*(25*R)+9*α + target R (24*(200*R)+27*α) ≤ span/2 := by
  have := minor_eq R
  have e : R/4*4 = R := Rat.div_mul_cancel (by decide)
  have f : R/128*128 = R := Rat.div_mul_cancel (by decide)
  have full : span/2*2 = span := Rat.div_mul_cancel (by decide)
  unfold crowded at hit
  unfold target
  grind

theorem fine (le : α ≤ minor R) (nn : 0 ≤ α) : 256*α ≤ R := by
  have := minor_eq R
  grind

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
