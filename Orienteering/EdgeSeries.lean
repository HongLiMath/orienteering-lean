import Orienteering.EdgeStep

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

open DP

theorem collect_size (I : Instance V) (rules : Lists T bs ps)
    (start : Safe T x) (finish : Safe T y)
    (tree : Tree f) (goal : Tree b)
    (initial : Compatible T f.graph full) (finalBlocks : Compatible T b.graph full)
    (a : V) (i j : Nat) (es : Pairs V) (dest : ∀ e ∈ es, b.graph.edge e.1 e.2) :
    (collectMenus I f b bs ps a x y i j es).length ≤ es.length * I.vertices.length ∧
    ∀ e ∈ collectMenus I f b bs ps a x y i j es,
      e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  induction es generalizing f with
  | nil => simp [collectMenus]
  | cons e es ih =>
    obtain ⟨u,z⟩ := e
    have mv := insert_move tree goal I (dest (u,z) (.head _))
    have first := step_size I rules start finish tree initial mv a i j
    have more := ih mv.tree (fun _ _ d c sub => mv.keep (initial d c sub) (finalBlocks d c sub))
      (fun e m => dest e (.tail _ m))
    rw [collectMenus]
    constructor
    · rw [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      exact Nat.add_le_add more.1 first.1
    intro e m
    exact (List.mem_append.mp m).elim (first.2 e) (more.2 e)

theorem collect_bridge (h : History I A lam fs s) (l : Ledger I A lam fs s rows)
    (start : A x = true) (finish : A y = true) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (rules : Lists h.hierarchy bs ps) (tree : Tree f) (goal : Tree b)
    (initial : ∀ ⦃D⦄, h.hierarchy.block D → Connected f.graph full D)
    (finalBlocks : ∀ ⦃D⦄, h.hierarchy.block D → Connected b.graph full D)
    (old : CloseEdges I fs f err) (last : CloseEdges I fs b err)
    (size : f.links.length ≤ n) (nonneg : 0 ≤ err)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (es : Pairs V) (dest : ∀ e ∈ es, b.graph.edge e.1 e.2)
    (missing : ∀ e ∈ b.links, f.graph.edge e.1 e.2 ∨ e ∈ es)
    (items : collectMenus I f b bs ps a x y i j es ⊆ slot.menu) :
    Bridge slot (4*lam) (surcharge I rows fs x y zs + 2 * (((n+1 : Nat) : Rat)*err))
      (score I f ps) (score I b ps) := by
  induction es generalizing f with
  | nil =>
    have path := visit_path I tree goal [] dest missing
    cases path with
    | finish _ eq =>
      rw [score_graph I rules.2 (h.safe start) tree.spanning eq]
      exact .stop _
  | cons e es ih =>
    obtain ⟨u,z⟩ := e
    have edge := dest (u,z) (.head _)
    have mv := insert_move tree goal I edge
    have close := next_close old last mv edge
    rw [collectMenus] at items
    have first := step_bridge (a := a) (i := i) (j := j) h l start finish zs incl rules tree initial
      mv old close size nonneg slot target base (fun _ m => items (List.mem_append.mpr (.inl m)))
    exact first.append (ih mv.tree (fun _ d => mv.keep (initial d) (finalBlocks d))
      close (Nat.le_trans mv.size size) (fun e m => dest e (.tail _ m))
      (next_missing mv missing) (fun _ m => items (List.mem_append.mpr (.inr m))))

end Wood

end Orienteering.Growth.Param
