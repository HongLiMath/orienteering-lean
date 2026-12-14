import Orienteering.BandAxisEmptyPlan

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

open Carve Carve.Band.Boundary
variable {ps : List (Part V)}


omit [DecidableEq V] in
theorem enlarged (pos : 0 ≤ R) (w : WithinStrip I a R x y o) (m : Nat)
    (scale : 25*R ≤ R') :
    WithinStrip (subdivide I m) (.inl a) R' (.inl x) (.inl y) (via m x y o) := by
  have nd := (refined_once m w.once).1
  obtain ⟨lim,sm⟩ := refined_strip pos w m
  rw [refined_route] at nd lim sm
  refine ⟨nd,fun e z bad => Rat.le_trans (lim e z bad) scale,?_⟩
  generalize route _ _ _ = vs at sm ⊢
  clear lim nd
  induction vs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys => exact ⟨by have := sm.1; grind,ih sm.2⟩

theorem simple_strip (sc : Scales c g β ρ γ R') (pos : 0 ≤ R)
    (min : 2 ≤ c.M) (scale : 25*R ≤ R') (fine : 256*((c.C:Rat)*g) ≤ R)
    (src : Strip.loc a b lo = x) (dst : Strip.loc a b hi = y)
    (ok : Strip.Inside I a lo hi (route x y o)) (orig : WithinStrip I a R x y o)
    (nets : Nets c (subdivide I m) g β k k' (refined m (route x y o)))
    (away : Strip.Limited (subdivide I m) (.inl a) γ (refined m (route x y o)))
    (skip : ¬ area.marks (route x y o)) :
    RouteTable.funded I a b (inner c I a b m g β ρ sc.nn) (RouteTable.steps I m) R
      (slack c g ρ) area lo hi (route x y o) := by
  have path := enlarged pos orig m scale
  rw [refined_route] at nets
  have s := no_window min sc.ap path nets
  have eq := (chain_steps (.inl x) (.inl y) (via m x y o)).trans (refined_route ..).symm
  apply handle sc pos src dst ok orig eq s (exterior_of_limited sc.pos away [])
  rw [no_window_price]
  have h := share_total (I := I) a m sc.ap fine (route x y o)
  exact ⟨by grind,fun k => (skip k).elim⟩

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
