import Orienteering.BandSearchCuts

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

variable (s : Settings V) (I : Instance V) (w : Guess V)
open Carve.Band.Boundary

theorem find (bound : Bounded s.M s.U w) (positive : 1 ≤ s.n)
    (gp : 0 < s.g) (tp : 0 ≤ t) (rp : 0 ≤ rad) (ap : 0 < s.α)
    (ratio : κ = (s.K:Rat)*s.g) (width : κ ≤ s.α)
    (edge : 2*s.g+4*t+2*(rad+t)+4*(rad+t) ≤ κ)
    (earn : s.g ≤ 2*s.g-2*(rad+t)-4*(rad+t))
    (time : (scale s.M (4*Carve.cash s.B s.K):Rat)*t ≤ s.α)
    (le : s.limit ≤ (s.m:Rat)*mesh s I) (diam : ∀ z, I.d s.x z ≤ s.limit)
    (pl : Placement I w.fixed (plan s I w) (board s I w) s.g t rad κ s.α s.β
      (feeL s.x s.β) (feeR s.y s.β) w.anchors walks s.n)
    (direct : total (metric I) ((board s I w).groups.flatMap Group.qs) + 4*s.α ≤ (s.B:Rat)*s.g)
    (cheap : total (metric I) (board s I w).transitions ≤ s.α)
    (right : (board s I w).groups.length ≤ s.M)
    (size : (board s I w).units + (board s I w).transitions.length ≤ s.M)
    (part : Batch.Contained ((board s I w).groups.flatMap walks) es)
    (incl : ∀ z, w.fixed z = true → z ∈ route s.x s.y zs)
    (sub : es.Sublist (Prune.Path.steps s.x s.y zs))
    (last : w.fixed s.y = true) (nn : 0 ≤ ρ)
    (merged : Cuts.Covered I w.fixed t es) (protect : Cuts.Covered I w.fixed t qs) :
    Cuts.Around I s.x s.y ρ zs qs (cuts s I) ∨
    ∃ u ∈ routes s I, reward I s.x s.y zs ≤ reward I s.x s.y u ∧
      length I s.x s.y u ≤ 2*length I s.x s.y zs - (I.d s.a s.y - I.d s.a s.x) +
        (((board s I w).gaps.length:Rat)*(1010*s.β) + 24*ρ + 36*s.α - (board s I w).gain I/2) := by
  have task := (listed s I w bound pl.fixed).1
  have clos : Cuts.closeToEnds I (fun _ => true) (plan s I w).x (plan s I w).y ρ := by
    simp [Cuts.closeToEnds]
  have core : job (Cuts.muted I (fun _ => true)) w.fixed ∈ taskList s I := task
  rcases pl.resolve positive gp tp rp ap ratio width edge earn direct cheap bound.1 right
    size time rfl task le diam part incl sub last nn clos core Rat.le_refl merged protect with cut|path
  · exact .inl (listed_cut s I w bound pl.fixed qs cut)
  right
  apply earned s I w bound pl.fixed
  apply paid path
  obtain ⟨_,geo,_⟩ := pl.geo
  have bp := (geo [] (by simp)).pos
  have h := fee_bound bp s.x s.y (board s I w).gaps
  rw [pl.gaps]
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
