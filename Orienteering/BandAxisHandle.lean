import Orienteering.BandAxisMount

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}

open RouteTable
variable {lo hi : Strip.State V} {o : List V}

variable {c : Parameters} {γ : Rat} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}

variable {area : Area I a R} {R' : Rat}


def slack (c : Parameters) (g ρ : Rat) := 24*ρ+27*((c.C:Rat)*g)

omit [DecidableEq V] in
theorem slack_nn (sc : Scales c g β ρ γ R') : 0 ≤ slack c g ρ := by
  have := sc.ap
  have := sc.rn
  have := sc.pos
  unfold slack
  grind

theorem handle (sc : Scales c g β ρ γ R') (pos : 0 ≤ R)
    (src : Strip.loc a b lo = x) (dst : Strip.loc a b hi = y)
    (ok : Strip.Inside I a lo hi (route x y o)) (orig : WithinStrip I a R x y o)
    (eq : Carve.chain (.inl x) edges = refined m (route x y o))
    (s : Segment c (subdivide I m) (.inl a) g β R' k k'
       (.inl x) (.inl y) edges parts marked n)
    (outside : Exterior (subdivide I m) (.inl a) γ (refined m (route x y o)) marked)
    (margin : RouteTable.allowance I R (slack c g ρ) (route x y o)
       (guaranteed (subdivide I m) (.inl x) (.inl y) β ((c.C:Rat)*g)
         parts (refined m (route x y o)).length) area) :
    RouteTable.funded I a b (inner c I a b m g β ρ sc.nn) (RouteTable.steps I m) R
      (slack c g ρ) area lo hi (route x y o) := by
  have w := install sc pos src dst ok orig eq s outside
  have nonneg := Rat.le_trans sc.pos sc.small
  have free := (Strip.small_bound nonneg s.lim s.small).1
  rw [eq] at free
  exact funded_via _ (steps_bound I m).1 src dst ok orig pos free margin w

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
