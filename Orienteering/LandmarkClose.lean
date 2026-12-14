import Orienteering.LandmarkOptions

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}


include ok in
/-- Restoring even degrees by trying the requests kept by the scan
and their complement avoids extracting and matching odd vertices. -/
theorem close_best (row : Row r.zone pins u v qs) (cmp : Compared r qs ds) (cnt : 1 ≤ r.count) :
    let ts := closeBest I r u v qs
    Bounded I r pins u v qs ts ∧
      total (metric I) qs ≤ 28*profit I (r.blocks I) (arcs ts) +
        20*slack I r [] qs ds + 14*I.d u v := by
  let kept := scan I r true [] qs
  let H := arcs kept
  have d := division I r [] qs
  have pass := subpass ok cnt row cmp (fun _ m => m) (Nat.le_refl _) Rat.le_refl true []
  obtain ⟨l,eq,a,same⟩ := corrections ok cnt row cmp d H
  obtain ⟨old,good,perm⟩ := blend_spec ok cmp same a.good
  have f := fit_pair row (scan_routes ok cmp true []).order pass l eq.symm
  have s := fit_tour row pass a old good perm
  obtain ⟨bound,left,right⟩ := choose_spec f s
  have cheap := scan_cheap ok cmp
  have totalCost := both_costs ok cmp H d
  have first := (paired_cost I (r.blocks I) eq.symm).1
  have second := (tour_cost I (r.blocks I) u v perm).1
  exact ⟨bound,parity_estimate cheap.1 cheap.2.2 totalCost first second left right⟩

end Orienteering.Discount.Landmark
