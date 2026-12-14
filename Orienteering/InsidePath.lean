import Orienteering.InsideStep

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

variable {vs₀ : List V} {K : Region V} {μ fee : Rat}

theorem inside_step_size (I : Instance V) (rules : Lists T bs ps)
    (start : Safe T x) (finish : Safe T y)
    (root : members xs x) (endpt : members xs y) (tree : Tree f) (mv : Move f w b u z)
    (c : Connected f.graph full (members xs)) (e : Connected w.graph full (members xs))
    (blocks : Compatible T f.graph (members xs))
    (a : V) (i j : Nat) :
    (insideMenu I f w xs bs ps a x y i j u z).length ≤ I.vertices.length ∧
    ∀ e ∈ insideMenu I f w xs bs ps a x y i j u z,
      e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  unfold insideMenu
  split
  · rename_i rise
    obtain ⟨_,_,_,conn,ord⟩ := local_order I rules start root tree mv c e blocks rise
    have keep := (survivors_ok f xs rules.2).1
    have collected := menu_collects ord conn (keep.root start root) (keep.root finish endpt) I a i j
    let g := exchangePlan I f bs ps xs u z
    have bound := menu_size I g.1 a x y i j (augmentedSet f ps xs u z) g.2
    exact ⟨Nat.le_trans (Nat.le_of_eq bound.1) (ord.length I),
      fun e m => ⟨collected e m,bound.2 e m⟩⟩
  simp

/-- Recompute the binary refinement on each current tree. The common
pruning masks are fixed for the entire sequence. -/
def insideTrees (I : Instance V) (f b : Wood V) (fs : List (Frame V)) (s : State V)
    (xs : List V) (ps : List (V → Bool)) (a x y : V) (i j : Nat) : Pairs V → List (Arc V)
  | [] => []
  | (u,z) :: es =>
    let w := insert I f b u z
    insideMenu I f w xs (layerList I (through f fs s)) ps a x y i j u z ++
      insideTrees I w b fs s xs ps a x y i j es

theorem inside_size (h₁ : History I A l fs s) (h₂ : History I A h gs q)
    (start : A x = true) (finish : A y = true) (tree : Tree f) (goal : Tree b)
    (initial : Retains f (joint fs s gs q)) (last : Retains b (joint fs s gs q))
    (d : joint fs s gs q (members vs₀)) (root : members vs₀ x) (endpt : members vs₀ y)
    (a : V) (i j : Nat) (es : Pairs V) (dest : ∀ e ∈ es, b.graph.edge e.1 e.2) :
    let tab := insideTrees I f b fs s vs₀ (commonRules I gs q fs s) a x y i j es
    tab.length ≤ es.length * I.vertices.length ∧
    ∀ e ∈ tab, e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  induction es generalizing f with
  | nil => simp [insideTrees]
  | cons e es ih =>
    obtain ⟨u,z⟩ := e
    have mv := insert_move tree goal I (dest (u,z) (.head _))
    have blocks := restricted (fitted_keeps h₁ h₂ initial _ d)
      (fun _ h => layer_connected (I := I) (through_subset f fs s) h)
    have first := inside_step_size I (fitted_spec h₁ h₂ initial) (fitted_safe h₁ h₂ initial start)
      (fitted_safe h₁ h₂ initial finish) root endpt tree mv (initial d)
      (mv.keep (initial d) (last d)) blocks a i j
    have more := ih mv.tree (fun _ d => mv.keep (initial d) (last d)) (fun e m => dest e (.tail _ m))
    rw [insideTrees]
    constructor
    · rw [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
      exact Nat.add_le_add more.1 first.1
    intro e m
    exact (List.mem_append.mp m).elim (first.2 e) (more.2 e)

theorem inside_path (k : Middle I A l h η ε fs s gs q us)
    (start : A x = true) (finish : A y = true) (zs : List V)
    (incl : ∀ z, A z = true → z ∈ route x y zs)
    (cut : Truncation (joint fs s gs q) (Prune.Path.vertices x y zs) (members vs₀))
    (tree : Tree f) (goal : Tree b)
    (initial : Retains f (joint fs s gs q)) (finalBlocks : Retains b (joint fs s gs q))
    (old : CloseEdges I fs f ε) (last : CloseEdges I fs b ε)
    (size : f.links.length ≤ n)
    (slot : Slot V) (target : slot.target = reward I x y zs)
    (base : slot.base = 2 * (length I x y zs - (I.d a y - I.d a x)))
    (es : Pairs V) (dest : ∀ e ∈ es, b.graph.edge e.1 e.2)
    (missing : ∀ e ∈ b.links, f.graph.edge e.1 e.2 ∨ e ∈ es)
    (items : insideTrees I f b fs s vs₀ (commonRules I gs q fs s) a x y i j es ⊆ slot.menu) :
    Bridge slot (4*l) (trimCost I us fs x y zs (charge I.vertices.length η) ε (n+1))
      (localScore I f (commonRules I gs q fs s) vs₀) (localScore I b (commonRules I gs q fs s) vs₀) := by
  induction es generalizing f with
  | nil =>
    have path := visit_path I tree goal [] dest missing
    cases path with
    | finish _ eq =>
      have rules := fitted_spec k.left k.right initial
      rw [local_agree I rules.2 (fitted_safe k.left k.right initial start)
        (cut.sub (incl x start)) (initial cut.block) eq]
      exact .stop _
  | cons e es ih =>
    obtain ⟨u,z⟩ := e
    have edge := dest (u,z) (.head _)
    have mv := insert_move tree goal I edge
    have close := next_close old last mv edge
    rw [insideTrees] at items
    have first := inside_step (a := a) (i := i) (j := j) k start finish zs incl cut tree initial
      (fun _ d => mv.keep (initial d) (finalBlocks d)) mv old close size slot target base (fun _ m => items (List.mem_append.mpr (.inl m)))
    exact first.append (ih mv.tree (fun _ d => mv.keep (initial d) (finalBlocks d))
      close (Nat.le_trans mv.size size) (fun e m => dest e (.tail _ m))
      (next_missing mv missing) (fun _ m => items (List.mem_append.mpr (.inr m))))

end Wood

end Orienteering.Growth.Param
