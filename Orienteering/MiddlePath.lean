import Orienteering.MiddleBridge

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

variable {es ds : Pairs V} {D B : Region V} {gs : List (Frame V)} {q : State V} {l h : Rat}

open DP
variable {η ε : Rat} {us : V → List (Atom V)} {M Z : Region V}


/-- Recompute the binary refinement on each current tree. The common
pruning masks are fixed for the entire sequence. -/
def acrossTrees (I : Instance V) (f b : Wood V) (fs : List (Frame V)) (s : State V)
    (ps : List (V → Bool)) (a x y : V) (i j : Nat) : Pairs V → List (Arc V)
  | [] => []
  | (u,z) :: es =>
    let w := insert I f b u z
    stepMenu I f w (layerList I (through f fs s)) ps a x y i j u z ++
      acrossTrees I w b fs s ps a x y i j es

theorem across_size (h₁ : History I A l fs s) (h₂ : History I A h gs q)
    (start : A x = true) (finish : A y = true) (tree : Tree f) (goal : Tree b)
    (initial : Retains f (joint fs s gs q)) (last : Retains b (joint fs s gs q))
    (a : V) (i j : Nat) (es : Pairs V) (dest : ∀ e ∈ es, b.graph.edge e.1 e.2) :
    let tab := acrossTrees I f b fs s (commonRules I gs q fs s) a x y i j es
    tab.length ≤ es.length * I.vertices.length ∧
    ∀ e ∈ tab, e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  induction es generalizing f with
  | nil => simp [acrossTrees]
  | cons e es ih =>
    obtain ⟨u,z⟩ := e
    have mv := insert_move tree goal I (dest (u,z) (.head _))
    have first := step_size I (fitted_spec h₁ h₂ initial) (fitted_safe h₁ h₂ initial start)
      (fitted_safe h₁ h₂ initial finish) tree (fitted_connected h₁ h₂ initial) mv a i j
    have more := ih mv.tree (fun _ d => mv.keep (initial d) (last d)) (fun e m => dest e (.tail _ m))
    rw [acrossTrees]
    constructor
    · rw [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      exact Nat.add_le_add more.1 first.1
    intro e m
    exact (List.mem_append.mp m).elim (first.2 e) (more.2 e)

theorem across_bridge (k : Middle I A l h η ε fs s gs q us)
    (start : A x = true) (finish : A y = true) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (tree : Tree f) (goal : Tree b)
    (initial : Retains f (joint fs s gs q)) (finalBlocks : Retains b (joint fs s gs q))
    (old : CloseEdges I fs f ε) (last : CloseEdges I fs b ε)
    (size : f.links.length ≤ n)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (es : Pairs V) (dest : ∀ e ∈ es, b.graph.edge e.1 e.2)
    (missing : ∀ e ∈ b.links, f.graph.edge e.1 e.2 ∨ e ∈ es)
    (items : acrossTrees I f b fs s (commonRules I gs q fs s) a x y i j es ⊆ slot.menu) :
    Bridge slot (4*l) (Middle.budget I us fs x y zs η ε (n+1))
      (score I f (commonRules I gs q fs s)) (score I b (commonRules I gs q fs s)) := by
  induction es generalizing f with
  | nil =>
    have path := visit_path I tree goal [] dest missing
    cases path with
    | finish _ eq =>
      have rules := fitted_spec k.left k.right initial
      rw [score_graph I rules.2 (fitted_safe k.left k.right initial start) tree.spanning eq]
      exact .stop _
  | cons e es ih =>
    obtain ⟨u,z⟩ := e
    have edge := dest (u,z) (.head _)
    have mv := insert_move tree goal I edge
    have close := next_close old last mv edge
    rw [acrossTrees] at items
    have first := fitted_step (a := a) (i := i) (j := j) k start finish zs incl tree initial
      mv old close size slot target base (fun _ m => items (List.mem_append.mpr (.inl m)))
    exact first.append (ih mv.tree (fun _ d => mv.keep (initial d) (finalBlocks d))
      close (Nat.le_trans mv.size size) (fun e m => dest e (.tail _ m))
      (next_missing mv missing) (fun _ m => items (List.mem_append.mpr (.inr m))))

end Wood

end Orienteering.Growth.Param
