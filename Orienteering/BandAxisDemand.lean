import Orienteering.BandAxisLift

namespace Orienteering.Discount.Window
open DP Growth
variable {V : Type} {I : Instance V} {p : V → Rat} {l r : V}
  {zs ds : List (V × V)} {R : Rat}

def embedEdge (e : V × V) := (some e.1,some e.2)

theorem lift_requests (l r : V) (zs : List (V × V)) :
    requests (some l) (some r) (zs.map embedEdge) = (requests l r zs).map embedEdge := by
  induction zs generalizing r with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨u,v⟩
    simp only [List.map_cons,embedEdge,requests,ih]

theorem lift_total (J : Instance (Option V)) (dist : ∀ x y, J.d (some x) (some y) = I.d x y)
    (ds : List (V × V)) :
    total (metric J) (ds.map embedEdge) = total (metric I) ds := by
  induction ds with
  | nil => rfl
  | cons e ds ih => rw [List.map_cons,total,total,ih]; simp only [metric,embedEdge,dist]

variable [DecidableEq V]

theorem lift_div (ds : List (V × V)) (v : Option V) :
    total (divergence v) (ds.map embedEdge) =
      match v with
      | some u => total (divergence u) ds
      | none => 0 := by
  cases v <;> induction ds <;> simp_all [total,divergence,embedEdge] <;> grind

end Orienteering.Discount.Window
