import Orienteering.BandCommon

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {w : V} {D : Rat} {zs : List V}

theorem in_range (m : mask I p zs t w) (mem : z ∈ zs) :
    I.d z w ≤ envelope I t :=
  of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp m z mem)).2

theorem focus_bound (m : mask I p zs t x) (mem : z ∈ zs) (u v : V) :
    (focused I x (mask I p zs t)).d u v ≤ 2*envelope I t := by
  let f := retract x (mask I p zs t)
  have near (w : V) : I.d z (f w) ≤ envelope I t := by
    unfold f retract
    split
    · next h => exact in_range h mem
    exact in_range m mem
  have l := near u
  have r := near v
  have bound := I.triangle (f u) z (f v)
  rw [I.symm (f u) z] at bound
  change I.d (f u) (f v) ≤ _
  grind

theorem compose_bound (nn : 0 ≤ t) (bound : ∀ u v, I.d u v ≤ D)
    (p : V → Rat) (z u v : V) :
    (metricAt I p z t nn).d u v ≤ 2*D := by
  have c : close p z t z := by simp [close]; grind
  apply Rat.le_trans (via_gate I c u v)
  have := bound u z
  have := bound z v
  unfold fee
  grind

theorem radius_bound (nn : 0 ≤ t) (m : mask I p [u,v] t x) (y z : V) :
    (common I p x [u,v] t nn).d y z ≤ 8*envelope I t := by
  let q := project I p x [u,v] t
  have first := compose_bound nn (focus_bound m (.head _)) q v
  have second := compose_bound nn first q u y z
  exact Rat.le_trans second (by grind)

end Orienteering.Discount.Carve.Band.Boundary
