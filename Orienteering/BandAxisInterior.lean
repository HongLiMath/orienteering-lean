import Orienteering.BandAxisVacant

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

theorem install_core (a x y : V) (β : Rat)
    (bound : Bounded M U w) (positive : 1 ≤ n)
    (gp : 0 < g) (k : 3 ≤ K) (c : K ≤ C)
    (diam : ∀ z, I.d x z ≤ ((Q*(I.vertices.length+1):Nat):Rat)*((C:Rat)*g)) (D H : Nat) (p : V → Rat)
    (mask : V → Bool) (coreTasks : List Job) :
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
    (windows w.steps = 0 → es = [] ∧ qs = []) →
    actualCharge s I w + saved ≤ shiftCost I (plan s I w) J a₀ ((book.states J a₀ b₀).vertex i) y₀ →
    Cuts.closeToEnds I mask x y ρ → job (Cuts.muted I mask) w.fixed ∈ coreTasks →
    top s.limit book.tasks ≤ top s.limit coreTasks →
    Cuts.Around I x y ρ zs qs (Cuts.catalog (Cuts.muted I mask) w.fixed coreTasks s.limit (mesh s I) s.m) ∨
      Component J a₀ b₀ book (24*ρ+27*s.α) i j
        (reward J ((book.states J a₀ b₀).vertex i) y₀ o)
        (referenceAt J a₀ y₀ (book.states J a₀ b₀) i j o) 0 saved := by
  intro s t rad κ hit eq res steps pl cheap size part incl sub last nn merged protect loc re le nov pay
  intro clos core cap
  have task : job I w.fixed ∈ book.tasks := List.mem_map.mpr ⟨_,hit,rfl⟩
  obtain ⟨tp,rp,ap,width,edge,earn,time⟩ := spacing M gp k c
  obtain ⟨right,direct⟩ := terms (d := board s I w) pl.loc (Rat.le_of_lt gp)
    (K := K) (C := C) rfl Rat.le_refl size
  have h : s.limit ≤ (s.m:Rat)*mesh s I := by
    have eq : (s.m:Rat)*mesh s I = s.limit := reaches I a x y g β M U D H K C Q n p
    rw [eq]
    exact Rat.le_refl
  let τ := if windows w.steps = 0 then (0:Rat) else t
  have pos : 0 ≤ t := Rat.le_of_lt tp
  have clock : 0 ≤ τ ∧ τ ≤ t := by unfold τ; split <;> grind
  have placed : Placement I w.fixed (plan s I w) (board s I w) g τ rad κ s.α β
      (feeL x β) (feeR y β) w.anchors walks n := by
    unfold τ
    split
    next none =>
      obtain ⟨ng,nl⟩ := empty_layout s I w none
      exact empty_clock pl ng nl
    exact pl
  have cov : Cuts.Covered I w.fixed τ es ∧ Cuts.Covered I w.fixed τ qs := by
    unfold τ
    split
    next none => simp [Cuts.Covered,(nov none).1,(nov none).2]
    exact ⟨merged,protect⟩
  have low : (scale M (4*Carve.cash (budget M K C) K):Rat)*τ ≤ s.α :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left clock.2 Rat.natCast_nonneg) time
  have edge' : 2*g+4*τ+2*(rad+τ)+4*(rad+τ) ≤ κ := by
    change 2*g+4*t+2*(rad+t)+4*(rad+t) ≤ κ at edge
    grind
  have earn' : g ≤ 2*g-2*(rad+τ)-4*(rad+τ) := by
    change g ≤ 2*g-2*(rad+t)-4*(rad+t) at earn
    grind
  have budgeted : 9*s.α ≤ allowanceFor I.vertices.length s.α w.steps ∨
      ((board s I w).groups = [] ∧ (board s I w).transitions = [] ∧
       τ = 0 ∧ shareOf I.vertices.length s.α ≤ allowanceFor I.vertices.length s.α w.steps) := by
    by_cases none : windows w.steps = 0
    · obtain ⟨ng,nl⟩ := empty_layout s I w none
      exact .inr ⟨ng,nl,if_pos none,by rw [allowanceFor,if_pos none]; exact Rat.le_refl⟩
    exact .inl (by rw [allowanceFor,if_neg none]; exact Rat.le_refl)
  rcases placed.offer positive gp clock.1 rp ap (K := K) rfl width edge' earn'
      (B := budget M K C) direct cheap bound.1 right size low rfl
      task h diam part incl sub last nn clos core cap cov.1 cov.2 _ budgeted with cut|pr
  · exact .inl cut
  right
  unfold request at hit
  apply Regions.component hit loc _ re le pay
  unfold Book.grid
  rw [eq,res,steps]
  exact pr


end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
