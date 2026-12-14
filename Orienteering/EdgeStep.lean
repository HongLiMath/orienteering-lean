import Orienteering.EdgeMenu

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

open DP

theorem step_bridge (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (start : A x = true) (finish : A y = true) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (rules : Lists h.hierarchy bs ps) (tree : Tree f)
    (compatible : ∀ ⦃D⦄, h.hierarchy.block D → Connected f.graph full D)
    (mv : Move f w b u z) (old : CloseEdges I fs f err) (more : CloseEdges I fs w err)
    (size : f.links.length ≤ n) (nonneg : 0 ≤ err)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (items : stepMenu I f w bs ps a x y i j u z ⊆ slot.menu) :
    Bridge slot (4*lam) (surcharge I rows fs x y zs + 2 * (((n+1 : Nat) : Rat)*err))
      (score I f ps) (score I w ps) := by
  by_cases rise : score I f ps < score I w ps
  · rw [stepMenu,if_pos rise] at items
    have safe := h.safe start
    have blocks : Compatible h.hierarchy f.graph full := fun _ _ _ d _ => compatible d
    obtain ⟨trace,large,edges,c,ord⟩ := rising_order I rules safe tree mv.tree blocks mv.only rise
    have missing := missing_on_rise I rules.2 safe tree mv rise
    obtain ⟨unique,bound⟩ := plan_links I f bs ps I.vertices tree.distinct missing
    let g := exchangePlan I f bs ps I.vertices u z
    have tight : CloseEdges I fs g.1 err := by
      intro a b e
      rcases edges e with uv | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact old uv
      · exact more mv.inserted
      exact more (w.graph.symm mv.inserted)
    have keep := (pruneTree_spec I f rules.2).1
    have br := exchanged_bridge (f := f) (w := g.1) (a := a) (i := i) (j := j) h l start y zs incl
      compatible trace c (keep.root safe trivial) (keep.root (h.safe finish) trivial)
      unique tight (Nat.le_trans bound (Nat.succ_le_succ size)) nonneg ord slot target base items
    rw [score_eq,score_eq]
    exact br.append (.decrease (rewardSet_mono I large) (.stop _))
  exact .decrease (by grind) (.stop _)

/-- Traverse target edges in their input order. Only upward changes in
the pruned reward cause a menu to be computed. -/
def collectMenus (I : Instance V) (f b : Wood V) (bs ps : List (V → Bool))
    (a x y : V) (i j : Nat) : Pairs V → List (Arc V)
  | [] => []
  | (u,z) :: es =>
    let w := insert I f b u z
    stepMenu I f w bs ps a x y i j u z ++ collectMenus I w b bs ps a x y i j es

omit [DecidableEq V] in
theorem next_missing {es : Pairs V}
    (mv : Move f w b u z)
    (missing : ∀ e ∈ b.links, f.graph.edge e.1 e.2 ∨ e ∈ (u,z) :: es) :
    ∀ e ∈ b.links, w.graph.edge e.1 e.2 ∨ e ∈ es := by
  intro e m
  rcases missing e m with old | rest
  · exact .inl (mv.retain old (.inl m))
  rcases List.mem_cons.mp rest with eq | t
  · subst e; exact .inl mv.inserted
  exact .inr t

theorem next_close (old : CloseEdges I fs f err) (dest : CloseEdges I fs b err)
    (mv : Move f w b u z) (edge : b.graph.edge u z) : CloseEdges I fs w err := by
  intro i j e
  rcases mv.only e with prev | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact old prev
  · exact dest edge
  exact dest (b.graph.symm edge)

end Wood

end Orienteering.Growth.Param
