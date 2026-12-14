import Orienteering.BandSearchShared

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {C Q : Nat} {w : Guess V} {T : Type} [DecidableEq T] {J : Instance T}
  {a₀ b₀ y₀ : T} {book : Book T} {restore : V → Option T} {i j : Nat}
  {o : List T} {saved : Rat}

theorem install (a x y : V) (β : Rat)
    (bound : Bounded M U w) (positive : 1 ≤ n)
    (gp : 0 < g) (k : 3 ≤ K) (c : K ≤ C)
    (diam : ∀ z, I.d x z ≤ ((Q*(I.vertices.length+1):Nat):Rat)*((C:Rat)*g)) (D H : Nat) (p : V → Rat) :
    let s := setup I a x y g β M U D H K C Q n p
    let t := sampleTime M K C g
    let rad := rootRadius g
    let κ := (K:Rat)*g
    request s I w restore i j y₀ ∈ book.queries →
    book.limit = s.limit → book.mesh = mesh s I → book.times = s.m →
    Placement I w.fixed (plan s I w) (board s I w) g t rad κ s.α β
      (feeL x β) (feeR y β) w.anchors walks n →
    total (metric I) (board s I w).transitions ≤ s.α →
    (board s I w).units + (board s I w).transitions.length ≤ M →
    Batch.Contained ((board s I w).groups.flatMap walks) es →
    (∀ z, w.fixed z = true → z ∈ route x y zs) →
    es.Sublist (Prune.Path.steps x y zs) →
    w.fixed y = true → 0 ≤ ρ →
    Cuts.Covered I w.fixed t es → Cuts.Covered I w.fixed t qs →
    Located I (plan s I w) J a₀ b₀ y₀ restore book.ports i j →
    reward I x y zs = reward J ((book.states J a₀ b₀).vertex i) y₀ o →
    length I x y zs ≤ length J ((book.states J a₀ b₀).vertex i) y₀ o →
    charge s I w + saved ≤ shiftCost I (plan s I w) J a₀ ((book.states J a₀ b₀).vertex i) y₀ →
    Cuts.Around I x y ρ zs qs (flags s I book.tasks s.limit (mesh s I) s.m) ∨
      Component J a₀ b₀ book (24*ρ+27*s.α) i j
        (reward J ((book.states J a₀ b₀).vertex i) y₀ o)
        (referenceAt J a₀ y₀ (book.states J a₀ b₀) i j o) 0 saved := by
  intro s t rad κ hit eq res steps pl cheap size part incl sub last nn merged protect loc re le pay
  have task : job I w.fixed ∈ book.tasks := List.mem_map.mpr ⟨_,hit,rfl⟩
  rcases shared a x y β bound positive gp k c diam D H p task pl cheap size part incl sub last nn
      merged protect with cut|pr
  · exact .inl cut
  right
  unfold request at hit
  apply Regions.component hit loc _ re le pay
  unfold Book.grid
  rw [eq,res,steps]
  exact pr

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
