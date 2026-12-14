import Orienteering.BandAxisDemand

namespace Orienteering.Discount.Window
open DP Growth
variable {V : Type} {I : Instance V} {p : V → Rat} {l r : V}
  {zs ds : List (V × V)} {R : Rat}

variable [DecidableEq V]

/-- The input to the lower bound is pointwise balance. The paths in
a flow can both split and change at the next multiplier. -/
theorem force_axis (I : Instance V) (lip : ∀ x y, p y - p x ≤ I.d x y)
    (req : ∀ v, total (divergence v) ds = total (divergence v) (requests l r zs))
    (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R)
    (spread : zs.Pairwise fun z w => p w.1 + 3*R ≤ p z.1)
    (dev : ∀ z ∈ zs, 2*(p z.2 - p z.1) < I.d z.1 z.2) :
    2*(p r - p l) + Transport.span I zs ≤ 2*total (metric I) ds := by
  obtain ⟨J,c,dist,shift⟩ := lift_axis I l lip
  have bal : ∀ v, total (divergence v) (ds.map embedEdge) =
      total (divergence v) (requests (some l) (some r) (zs.map embedEdge)) := by
    intro v
    rw [lift_requests,lift_div,lift_div]
    cases v with
    | none => rfl
    | some v => exact req v
  have small : ∀ z ∈ zs.map embedEdge, J.d z.1 z.2 ≤ R := by
    intro z h
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
    simp only [embedEdge,dist]; exact sizes e m
  have sep : Transport.Separated J none R (zs.map embedEdge) := by
    apply List.pairwise_map.mpr
    apply spread.imp
    intro z w h
    simp only [embedEdge,shift]
    grind
  have back : ∀ z ∈ zs.map embedEdge, 2*(J.d none z.2 - J.d none z.1) < J.d z.1 z.2 := by
    intro z h
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
    simp only [embedEdge,shift,dist]
    have := dev e m
    grind
  have low := force_length J bal small sep back
  change 2*(J.d none (some r) - J.d none (some l)) +
    total (metric J) (zs.map embedEdge) ≤ 2*total (metric J) (ds.map embedEdge) at low
  rw [shift,shift,lift_total J dist,lift_total J dist] at low
  change 2*(p r - p l) + total (metric I) zs ≤ _
  grind

end Orienteering.Discount.Window
