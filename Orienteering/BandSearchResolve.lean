import Orienteering.BandSearchClock

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {C Q : Nat} {w : Guess V}

/-- The comparison, its interior edges, and the selected guess are
quantified only in the guarantee of the two computed lists. -/
theorem resolve (a x y : V) (β : Rat)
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
      length I x y u ≤ 2*length I x y zs - (I.d a y - I.d a x) +
        (((board s I w).gaps.length:Rat)*(1010*β) + 24*ρ + 36*s.α - (board s I w).gain I/2) := by
  intro s t rad κ pl cheap size part incl sub last nn merged protect
  obtain ⟨tp,rp,ap,width,edge,earn,time⟩ := spacing M gp k c
  obtain ⟨right,direct⟩ := terms (d := board s I w) pl.loc (Rat.le_of_lt gp)
    (K := K) (C := C) rfl Rat.le_refl size
  have h : s.limit ≤ (s.m:Rat)*mesh s I := by
    have eq : (s.m:Rat)*mesh s I = s.limit := reaches I a x y g β M U D H K C Q n p
    rw [eq]
    exact Rat.le_refl
  exact find s I w bound positive gp (Rat.le_of_lt tp) rp ap rfl width edge earn time h diam
    pl direct cheap right size part incl sub last nn merged protect

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
