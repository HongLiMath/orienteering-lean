import Orienteering.WindowGroups

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Batch
variable {p : Nat} {D : Rat} {jobs : List (Group V)} {j k : Group V}
  {walks : Group V → List (V × V)} {sol : Group V → List (Trip V)}


variable {Z : List V} {ρ t : Rat} {l r a : V} {zs links : List (V × V)}

/-- The cost of all groups is paid from one interior slack. Only
the price of excluded sets and the accuracy term are added. -/
theorem grouped (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p) (sep : Disjoint jobs)
    (comp : applies jobs walks n) (part : Contained (jobs.flatMap walks) es)
    {rows : V → List (Prune.Atom V)}
    (ledger : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (tp : 0 ≤ t) (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (margin : Margin I jobs walks Z ρ) (K : Nat) :
    let fs := (run I A lam).periods
    let sol := solveGroup I A lam D n p
    good jobs sol ∧ (Many I fs jobs walks Z ρ K ∨
      total (metric I) (allArcs jobs sol) - 2*total Block.weight (claimed I fs jobs sol) ≤
        Prune.Path.inside I.d (I.vertices.flatMap rows) es +
        2*(((Z.length + K : Nat) : Rat)*t) + (I.vertices.length : Rat)*D/(p : Rat)) := by
  obtain ⟨ok,le⟩ := solve_spec I fixed pos bound pp sep comp
  refine ⟨ok,?_⟩
  rcases price_or_pack pos tp merged margin K with low | many
  · have h := (record I A pos).1
    have cmp := interior_le h part
    rw [interior_price h ledger es] at cmp
    have err := error_bound h fixed bound pp
    exact .inr (by grind)
  exact .inl many

theorem grouped_saving (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (bound : ∀ y, I.d x y ≤ D) (pp : 0 < p) (sep : Disjoint jobs)
    (comp : applies jobs walks n) (part : Contained (jobs.flatMap walks) es)
    {rows : V → List (Prune.Atom V)}
    (ledger : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (tp : 0 ≤ t) (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (margin : Margin I jobs walks Z ρ) (K : Nat)
    (req : ∀ v, total (divergence v) (jobs.flatMap Group.qs ++ links) =
      total (divergence v) (requests l r zs))
    (sizes : ∀ z ∈ zs, I.d z.1 z.2 ≤ R) (spread : Transport.Separated I a R zs)
    (dev : ∀ z ∈ zs, 2*(I.d a z.2 - I.d a z.1) < I.d z.1 z.2) :
    let fs := (run I A lam).periods
    let sol := solveGroup I A lam D n p
    let h := total (metric I) (allArcs jobs sol ++ links)
    let refund := 2 * total Block.weight (claimed I fs jobs sol)
    let interior := Prune.Path.inside I.d (I.vertices.flatMap rows) es
    let extra := 2*(((Z.length+K : Nat) : Rat)*t) + (I.vertices.length : Rat)*D/(p : Rat)
    Many I fs jobs walks Z ρ K ∨
      2*(I.d a r - I.d a l) + Transport.span I zs ≤
        2*(2*refund-h) + 4*(interior + extra + total (metric I) links) := by
  obtain ⟨ok,many | cost⟩ := grouped I fixed pos bound pp sep comp part ledger tp merged margin K
  · exact .inl many
  have long := ok.long I req sizes spread dev
  rw [total_append] at long
  right
  rw [total_append]
  grind


end Batch

end Orienteering.Discount
