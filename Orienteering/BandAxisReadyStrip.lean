import Orienteering.BandAxisRegime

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

open Series.Landmarks
open Carve.Band.Boundary
variable (s : Choice)


structure Data (s : Choice) (I : Instance V) [DecidableEq V] (a : V) (R : Rat)
    (x y : V) (o : List V) : Prop where
  pos : 0 < R
  w : WithinStrip I a R x y o
  nets : ∀ j, Nets (config s) (subdivide I (stepsize s)) (s.mesh R) (widthOf R j)
    (secondary s) (primary s) (refined (stepsize s) (route x y o))
  picks : Blocks.CanPlan (config s) (subdivide I (stepsize s)) (.inl a) (s.mesh R)
    (125*R) (bandWidth R) requestCount s.maximum (charge s R)
    (refined (stepsize s) (route x y o))

theorem strip_data (pos : 0 < R) (light : AllLight I a R breadth (level s) vs)
    (lim : Strip.Limited I a R vs) (sub : List.IsInfix (route x y o) vs)
    (w : WithinStrip I a R x y o) : Data s I a R x y o := by
  obtain ⟨quota,coarse,fine⟩ := capacities s
  have np := Rat.le_of_lt pos
  refine ⟨pos,w,fun j => ?_,?_⟩
  · obtain ⟨r,f⟩ := radius_bounds s pos (range j pos).1
    obtain ⟨u,v⟩ := reach_bound s pos
    obtain ⟨t,l,_,_⟩ := radii s pos
    obtain ⟨a₁,a₂⟩ := threshold_eq s R
    exact light_nets _ light lim w.small sub w.once np r u v (Rat.le_of_lt t)
      (mesh_bound s pos) fine (by rw [a₁]; exact Rat.le_refl)
      (Rat.le_trans (Rat.le_of_lt t) l) f coarse (by rw [a₂]; exact Rat.le_refl)
  · have cap := (enlarged np w (stepsize s) (show 25*R ≤ 125*R by grind)).limited
    rw [← refined_route] at cap
    exact Blocks.prepare_plans s ep tp many (first s) (config s).U (config s).F wp
      light lim pos sub w.small w.once (broad s pos) quota (s.fine_common (deep s) pos)
      (by grind) cap

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
