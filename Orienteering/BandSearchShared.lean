import Orienteering.BandSearchQueries

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {C Q : Nat} {w : Guess V}

def charge (s : Settings V) (I : Instance V) (w : Guess V) :=
  let b := plan s I w
  total (feeL s.x s.β) b.gaps + total (feeR s.y s.β) b.gaps + 9*s.α - (board s I w).gain I/2

theorem shared (a x y : V) (β : Rat)
    (bound : Bounded M U w) (positive : 1 ≤ n)
    (gp : 0 < g) (k : 3 ≤ K) (c : K ≤ C)
    (diam : ∀ z, I.d x z ≤ ((Q*(I.vertices.length+1):Nat):Rat)*((C:Rat)*g)) (D H : Nat) (p : V → Rat) :
    let s := setup I a x y g β M U D H K C Q n p
    let t := sampleTime M K C g
    let rad := rootRadius g
    let κ := (K:Rat)*g
    job I w.fixed ∈ js →
    Placement I w.fixed (plan s I w) (board s I w) g t rad κ s.α β
      (feeL x β) (feeR y β) w.anchors walks n →
    total (metric I) (board s I w).transitions ≤ s.α →
    (board s I w).units + (board s I w).transitions.length ≤ M →
    Batch.Contained ((board s I w).groups.flatMap walks) es →
    (∀ z, w.fixed z = true → z ∈ route x y zs) →
    es.Sublist (Prune.Path.steps x y zs) →
    w.fixed y = true → 0 ≤ ρ →
    Cuts.Covered I w.fixed t es → Cuts.Covered I w.fixed t qs →
    Cuts.Around I x y ρ zs qs (flags s I js s.limit (mesh s I) s.m) ∨
      Offer I (plan s I w) (trial s I w js) zs
        (grid js s.limit (mesh s I) s.m) (top s.limit js) (charge s I w) (24*ρ+27*s.α) := by
  intro s t rad κ task pl cheap size part incl sub last nn merged protect
  obtain ⟨tp,rp,ap,width,edge,earn,time⟩ := spacing M gp k c
  obtain ⟨right,direct⟩ := terms (d := board s I w) pl.loc (Rat.le_of_lt gp)
    (K := K) (C := C) rfl Rat.le_refl size
  have h : s.limit ≤ (s.m:Rat)*mesh s I := by
    have eq : (s.m:Rat)*mesh s I = s.limit := reaches I a x y g β M U D H K C Q n p
    rw [eq]
    exact Rat.le_refl
  have clos : Cuts.closeToEnds I (fun _ => true) (plan s I w).x (plan s I w).y ρ := by
    simp [Cuts.closeToEnds]
  have core : job (Cuts.muted I (fun _ => true)) w.fixed ∈ js := task
  rcases pl.offer positive gp (Rat.le_of_lt tp) rp ap (K := K) rfl width edge earn
      (B := budget M K C) direct cheap bound.1 right size time rfl
      task h diam part incl sub last nn clos core Rat.le_refl merged protect (9*s.α) (.inl Rat.le_refl) with cut|ok
  · exact .inl (flag_hit s I w js _ _ _ bound pl.fixed cut)
  exact .inr ok

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
