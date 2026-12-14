import Orienteering.BandAxisRebate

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


theorem from_price {h : Rat} (nn : 0 ≤ β) (ap : 0 ≤ α) (small : α ≤ minor R)
    (count : (markers (.inl x) (.inl y) parts).length ≤ 8*windows parts)
    (hp : 0 ≤ h)
    (pay : (windows parts:Rat)*(4040*β+9*α) + h ≤
      Transport.span (subdivide I m) (reversals parts)/2)
    (mark : area.marks vs → target R ε ≤ h) :
    RouteTable.allowance I R ε vs (guaranteed (subdivide I m) (.inl x) (.inl y)
      β α parts (refined m vs).length) area := by
  have z := price nn count (share_total (I := I) a m ap (fine small ap) vs) pay
  refine ⟨Rat.le_trans hp z,fun hit => Rat.le_trans ?_ z⟩
  have eq : (Grid.size I:Rat)*Grid.unit I R = R/128 := by
    have w := Grid.unit_eq I R
    have e : R/128*128 = R := Rat.div_mul_cancel (by decide)
    grind
  rw [eq]
  exact mark hit

theorem from_scan (pos : 0 < R) (ap : 0 ≤ α) (small : α ≤ minor R)
    (count : (markers (.inl x) (.inl y) parts).length ≤ 8*windows parts)
    (gain : (windows parts:Rat)*medium R ≤ Transport.span (subdivide I m) (reversals parts))
    (mark : area.marks vs → target R ε ≤
      7*(Transport.span (subdivide I m) (reversals parts)/16)) :
    RouteTable.allowance I R ε vs (guaranteed (subdivide I m) (.inl x) (.inl y)
      (minor R) α parts (refined m vs).length) area := by
  obtain ⟨bp,le,_⟩ := scales pos
  refine from_price (Rat.le_of_lt bp) ap small count ?_ (dispersed pos small gain) mark
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := windows parts))
    (Rat.le_trans (Rat.le_of_lt bp) le)
  have k : Transport.span (subdivide I m) (reversals parts)/16*16 =
      Transport.span (subdivide I m) (reversals parts) := Rat.div_mul_cancel (by decide)
  grind

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
