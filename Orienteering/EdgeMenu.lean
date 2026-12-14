import Orienteering.EdgePlan

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

def stepMenu (I : Instance V) (f w : Wood V) (bs ps : List (V → Bool))
    (a x y : V) (i j : Nat) (u z : V) : List (DP.Arc V) :=
  if score I f ps < score I w ps then
    let g := exchangePlan I f bs ps I.vertices u z
    menu I g.1 a x y i j (augmentedSet f ps I.vertices u z) g.2
  else []

theorem score_graph (I : Instance V) (rules : Describes T ps)
    (safe : Safe T v) (c : Connected f.graph full full) (eq : f.graph = w.graph) :
    score I f ps = score I w ps := by
  obtain ⟨p,k⟩ := pruneTree_spec I f rules
  obtain ⟨r,t⟩ := pruneTree_spec I w rules
  rw [← eq] at r t
  rw [score_eq,score_eq,p.unique r c trivial safe k t]

theorem missing_on_rise (I : Instance V) (rules : Describes T ps)
    (safe : Safe T v) (a : Tree f) (mv : Move f w b u z)
    (rise : score I f ps < score I w ps) : ¬ f.graph.edge u z := by
  intro uz
  have sub : ∀ ⦃i j⦄, w.graph.edge i j → f.graph.edge i j := by
    intro i j e
    rcases mv.only e with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact old
    · exact uz
    exact f.graph.symm uz
  have same := a.unique mv.tree I sub
  have eq := score_graph I rules safe a.spanning same
  exact Rat.not_le.mpr rise (by rw [eq]; exact Rat.le_refl)

theorem menu_collects {g : Wood V}
    (ord : Order (Charged T f.graph g.graph (members xs)) (members xs) F vs)
    (c : Connected g.graph (members xs) full) (start : F x) (finish : F y)
    (I : Instance V) (a : V) (i j : Nat) :
    ∀ e ∈ menu I g a x y i j xs vs, e.credit ≤ value I (e.emit ++ [y]) := by
  intro e m
  obtain ⟨⟨ys,v⟩,mem,rfl⟩ := List.mem_map.mp m
  have state : (members ys,v) ∈ states (members xs) vs := by
    rw [← views_eq]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨conn,sub,_⟩ := ord.stage (f := g) c state
  exact (offer_ok I a i j conn (sub start) (sub finish)).2.1

theorem step_size (I : Instance V) (rules : Lists T bs ps)
    (start : Safe T x) (finish : Safe T y)
    (tree : Tree f) (blocks : Compatible T f.graph full) (mv : Move f w b u z)
    (a : V) (i j : Nat) :
    (stepMenu I f w bs ps a x y i j u z).length ≤ I.vertices.length ∧
    ∀ e ∈ stepMenu I f w bs ps a x y i j u z,
      e.credit ≤ value I (e.emit ++ [y]) ∧ e.emit.length ≤ 2 * I.vertices.length + 1 := by
  unfold stepMenu
  split
  · rename_i rise
    obtain ⟨_,_,_,conn,ord⟩ := rising_order I rules start tree mv.tree blocks mv.only rise
    have keep := (pruneTree_spec I f rules.2).1
    have collected := menu_collects ord conn (keep.root start trivial) (keep.root finish trivial) I a i j
    let g := exchangePlan I f bs ps I.vertices u z
    have bound := menu_size I g.1 a x y i j (augmentedSet f ps I.vertices u z) g.2
    exact ⟨Nat.le_trans (Nat.le_of_eq bound.1) (ord.length I),
      fun e m => ⟨collected e m,bound.2 e m⟩⟩
  simp

end Wood

end Orienteering.Growth.Param
