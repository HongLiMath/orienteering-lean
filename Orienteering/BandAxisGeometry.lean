import Orienteering.BandAxisPorts

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

theorem realized (nn : 0 ≤ s.β)
    (axis : s.p = project I p s.x (posts s.x s.y w) s.β)
    (eq : J = Carve.Band.Boundary.common I p s.x (posts s.x s.y w) s.β nn) :
    ∀ e, Gap.Realizable J (plan s J w).allowed (plan s J w).n e := by
  subst J
  intro e
  rw [allows,axis]
  change Gap.Realizable _ _ (Carve.Band.Boundary.common I p s.x (posts s.x s.y w) s.β nn).vertices.length e
  rw [(common_profiles I p s.x nn (posts s.x s.y w)).1]
  exact common_expand I p s.x nn _ e

theorem price_geometry (nn : 0 ≤ s.β)
    (lip : ∀ u v, p v - p u ≤ I.d u v)
    (axis : s.p = project I p s.x (posts s.x s.y w) s.β)
    (eq : J = Carve.Band.Boundary.common I p s.x (posts s.x s.y w) s.β nn)
    (root : mask I p (posts s.x s.y w) s.β s.x)
    (kept : ∀ z ∈ posts s.x s.y w, mask I p (posts s.x s.y w) s.β z)
    (ord : Ordered s.p s.x s.y (posts s.x s.y w) (gaps w.steps) s.β) :
    let b := plan s J w
    let d := board s J w
    (∀ ds, (∀ e ∈ ds, b.allowed e) →
       Gap.Geometry J [] ds s.p s.β (feeL s.x s.β) (feeR s.y s.β) b.gaps) ∧
    d.progress s.p + (J.d b.a b.y - J.d b.a b.x) - (s.p b.y - s.p b.x) ≤ d.width J b.a := by
  intro b d
  constructor
  · intro ds ok
    change ∀ e ∈ ds, (plan s J w).allowed e at ok
    rw [allows,axis] at ok
    change Gap.Geometry J [] ds s.p s.β _ _ (board s J w).gaps
    rw [slots,axis,eq]
    rw [axis] at ord
    exact geometry nn lip root kept ord (by simp) ok
  change (board s J w).progress s.p + (J.d s.a s.y - J.d s.a s.x) -
    (s.p s.y - s.p s.x) ≤ (board s J w).width J s.a
  rw [(account J s w).1]
  unfold correction
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
