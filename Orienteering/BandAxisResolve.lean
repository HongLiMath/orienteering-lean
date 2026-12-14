import Orienteering.BandAxisAccount
import Orienteering.BandSearchInstall

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


open Carve.Band.Boundary
variable {C Q : Nat} {w : Guess V}

/-- Both conclusions concern one entry of the computed list. The
correction in the layout disappears from the bound. -/
theorem resolve_axis (a x y : V) (β : Rat)
    (bound : Bounded M U w) (positive : 1 ≤ n)
    (gp : 0 < g) (k : 3 ≤ K) (c : K ≤ C)
    (diam : ∀ z, I.d x z ≤ ((Q*(I.vertices.length+1):Nat):Rat)*((C:Rat)*g)) (D H : Nat) (p : V → Rat) :
    let s := setup I a x y g β M U D H K C Q n p
    let t := sampleTime M K C g
    let rad := rootRadius g
    let κ := (K:Rat)*g
    Placement I w.fixed (plan s I w) (board s I w) g t rad κ s.α β
      (feeL x β) (feeR y β) w.anchors walks n →
    total (metric I) (board s I w).transitions ≤ s.α →
    (board s I w).units + (board s I w).transitions.length ≤ M →
    Batch.Contained ((board s I w).groups.flatMap walks) es →
    (∀ z, w.fixed z = true → z ∈ route x y zs) →
    es.Sublist (Prune.Path.steps x y zs) →
    w.fixed y = true → 0 ≤ ρ →
    Cuts.Covered I w.fixed t es → Cuts.Covered I w.fixed t qs →
    Cuts.Around I x y ρ zs qs (cuts s I) ∨
    ∃ u ∈ routes s I, reward I x y zs ≤ reward I x y u ∧
      length I x y u ≤ 2*length I x y zs - (p y - p x) +
        (((board s I w).gaps.length:Rat)*(1010*β) + 24*ρ + 36*s.α - Transport.span I (reversals w.steps)/2) := by
  intro s t rad κ pl cheap size part incl sub last nn merged protect
  rcases resolve a x y β bound positive gp k c diam D H p pl cheap size part incl sub last nn
      merged protect with cut|⟨u,m,h,le⟩
  · exact .inl cut
  refine .inr ⟨u,m,h,?_⟩
  have eq : I.d a y - I.d a x + (board s I w).gain I/2 =
      p y - p x + Transport.span I (reversals w.steps)/2 := exact_credit I s w
  change length I x y u ≤ 2*length I x y zs - (I.d a y - I.d a x) +
      (((board s I w).gaps.length:Rat)*(1010*β) + 24*ρ + 36*s.α - (board s I w).gain I/2) at le
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
