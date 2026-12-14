import Orienteering.BandGridWork
import Orienteering.BandRadius

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}

omit [DecidableEq V] in
theorem enough_ticks (I : Instance V) (nn : 0 ≤ t) :
    (I.vertices.length:Rat)*(8*envelope I t) ≤
    ((ticks I.vertices.length+1 : Nat):Rat)*t := by
  let n := I.vertices.length
  have size : 12582912*(n*n) ≤ ticks n + 1 :=
    Nat.le_trans (Nat.mul_le_mul (by decide : 12582912 ≤ 16777216)
      (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n))) (Nat.le_succ _)
  have pay := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) nn
  rw [Rat.natCast_mul,Rat.natCast_mul] at pay
  apply Rat.le_trans _ pay
  unfold envelope n
  grind

omit [DecidableEq V] in
theorem peak_le (f : V → Rat) (vs : List V) (pos : 0 ≤ D)
    (bd : ∀ v, f v ≤ D) : peak f vs ≤ D := by
  induction vs with
  | nil => exact pos
  | cons z vs ih =>
    rw [peak]; split
    · exact ih
    exact bd z

omit [DecidableEq V] in
theorem small_radius (nn : 0 ≤ t) (m : mask I p [u,v] t x) :
    cap (common I p x [u,v] t nn) x ≤ 8*envelope I t := by
  have bd := radius_bound nn m x
  exact peak_le _ _ (Rat.le_trans ((common I p x [u,v] t nn).nonneg x x) (bd x)) bd

omit [DecidableEq V] in
theorem total_radius (nn : 0 ≤ t) (m : mask I p [u,v] t x) :
    let J := common I p x [u,v] t nn
    (J.vertices.length:Rat) * cap J x ≤ ((ticks I.vertices.length+1 : Nat):Rat)*t := by
  intro J
  rw [show J.vertices = I.vertices from (common_profiles ..).1]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (small_radius nn m) Rat.natCast_nonneg)
    (enough_ticks I nn)

omit [DecidableEq V] in
theorem cap_small (nn : 0 ≤ t) (m : mask I p [u,v] t x) :
    let J := common I p x [u,v] t nn
    cap J x ≤ ((ticks I.vertices.length+1 : Nat):Rat)*t := by
  intro J
  have one : (1:Rat) ≤ (J.vertices.length:Rat) :=
    Rat.natCast_le_natCast.mpr (show 1 ≤ J.vertices.length from List.length_pos_of_mem (J.complete x))
  have nonneg := Rat.le_trans (J.nonneg x x) (cap_bound J x x)
  have le := Rat.mul_le_mul_of_nonneg_right one nonneg
  rw [Rat.one_mul] at le
  exact Rat.le_trans le (total_radius nn m)

omit [DecidableEq V] in
theorem divide {d : Rat} (le : d ≤ ((k+1:Nat):Rat)*t) :
    d/((k+1:Nat):Rat) ≤ t := by
  have pos := Rat.natCast_pos.mpr (Nat.succ_pos k)
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm t]
  exact le

theorem flow_error (nn : 0 ≤ t) (m : mask I p [u,v] t x)
    (fixed : A x) (pos : 0 ≤ lam) (Z : Zone V) (ds : List (V × V)) :
    let J := common I p x [u,v] t nn
    let bs := Zone.pool J Z (Growth.run J A lam).periods ds
    total Discount.Block.weight bs / ((ticks I.vertices.length+1:Nat):Rat) ≤ t := by
  intro J bs
  have hist := (record J A pos).1
  have ub := (eligible_bounds hist fixed (radius_bound nn m x) ds).2
  have eq : J.vertices = I.vertices := (common_profiles ..).1
  rw [eq] at ub
  apply divide
  apply Rat.le_trans _ (Rat.le_trans ub (enough_ticks I nn))
  exact skip_nonneg (Zone.acceptsBlock J Z) Discount.Block.weight (fun b _ => b.pos)

end Orienteering.Discount.Carve.Band.Boundary
