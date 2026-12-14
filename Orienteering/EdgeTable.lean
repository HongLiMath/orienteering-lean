import Orienteering.EdgeSeries

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

open DP

/-- The whole sequence of exchanges shares a single additive term.
The selected reward increase occurs in one step of this sequence. -/
theorem exchange_interpolation (h : History I A lam fs s) (start : A x = true)
    (finish : A y = true) (pos : 0 ≤ lam) (rules : Lists h.hierarchy bs ps)
    (tree : Tree f) (goal : Tree b)
    (initial : ∀ ⦃D⦄, h.hierarchy.block D → Connected f.graph full D)
    (finalBlocks : ∀ ⦃D⦄, h.hierarchy.block D → Connected b.graph full D)
    (old : CloseEdges I fs f err) (last : CloseEdges I fs b err)
    (size : f.links.length ≤ n) (nonneg : 0 ≤ err) (a : V) (i j : Nat) :
    let table := collectMenus I f b bs ps a x y i j b.links
    table.length ≤ b.links.length * I.vertices.length ∧
    (∀ e ∈ table, e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1) ∧
    ∃ rows, Ledger I A lam fs s rows ∧
      ∀ zs, (∀ z, A z = true → z ∈ route x y zs) →
        ∀ q, score I f ps < q → q ≤ score I b ps →
          ∃ e ∈ table, q ≤ e.credit ∧ e.cost ≤ 2*(length I x y zs - (I.d a y - I.d a x)) +
            4*lam*(q - reward I x y zs) +
              (surcharge I rows fs x y zs + 2 * (((n+1 : Nat) : Rat)*err)) := by
  have dest : ∀ e ∈ b.links, b.graph.edge e.1 e.2 := fun _ m => .inl m
  have item := collect_size I rules (h.safe start) (h.safe finish) tree goal
    (fun _ _ _ d _ => initial d) (fun _ _ _ d _ => finalBlocks d) a i j _ dest
  obtain ⟨rows,l⟩ := h.ledger
  refine ⟨item.1,item.2,rows,l,?_⟩
  intro zs incl q lo hi
  let e := offer I f a x y i j (survivors f ps I.vertices)
  let r := offer I b a x y i j (survivors b ps I.vertices)
  let slot : Slot V := ⟨reward I x y zs,2*(length I x y zs - (I.d a y - I.d a x)),
    e,r,collectMenus I f b bs ps a x y i j b.links⟩
  have chain := collect_bridge (a := a) (i := i) (j := j) h l start finish zs incl rules tree goal
    initial finalBlocks old last size nonneg slot rfl rfl b.links dest
    (fun _ mem => .inr mem) (fun _ m => m)
  exact chain.cross (by grind) lo hi

end Wood

end Orienteering.Growth.Param
