import Orienteering.CarveRetreat

namespace Orienteering.Discount.Carve.Scales

variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V} {R T H L : Rat}

open Growth DP
variable {zs : List (V × V)} {es : List (Transport.Edge V)} {ts : List (Trip V)}

/-- Negative projection steps need no spacing condition. The original
projection is already a dual certificate for all of them at once. -/
theorem flow_drop [DecidableEq V] (a : V) (bal : Transport.Balance x y zs es)
    (pos : ∀ e ∈ es, 0 ≤ e.amount) (I : Instance V) :
    I.d a y - I.d a x + 2*Transport.reverseGain I a zs ≤ Transport.volume I es := by
  have lip : ∀ u v, I.d a v - I.d a u ≤ I.d u v := by
    intro u v
    have := I.triangle a u v
    grind
  have h := Transport.dual I (I.d a) lip pos
  rw [Transport.Balance.test I bal (I.d a)] at h
  exact h

theorem paired_drop [DecidableEq V] (I : Instance V) (a : V)
    (paired : Paired (requests x y zs) ts) :
    I.d a y - I.d a x + 2*Transport.reverseGain I a zs ≤ total (metric I) (arcs ts) := by
  have bal : Transport.Balance x y zs (asFlow (arcs ts)) := by
    intro v
    rw [as_net,paired.net,request_net]
  rw [← volume_eq]
  refine flow_drop a bal ?_ I
  intro e m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  exact show (0 : Rat) ≤ 1 by decide

end Orienteering.Discount.Carve.Scales
