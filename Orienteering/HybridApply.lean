import Orienteering.HybridBounds

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}


variable {l r limit : Rat} {js : List Job}

theorem no_loop (h : History I A lam fs s) (e : (graph fs).edge i j) : i ≠ j := by
  induction h with
  | beginRun => simp [graph,links] at e
  | @event fs s o prev ok ih =>
    obtain ⟨t,m⟩ := o
    cases m with
    | deactivate => rw [graph_expiry] at e; exact ih e
    | join x y =>
      have ne := (edge_time (chosen_link ok)).1
      rcases (graph_next ..).mp e with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ih old
      · grind
      grind

theorem complete_tree (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam) :
    (completeTree I A lam).Tree := by
  have v := complete_valid I A pos
  exact ⟨v.forest,(spanning I pos fixed).2.1,v.distinct,fun _ _ e => no_loop (record I A pos).1 e⟩

theorem complete_size (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) :
    (completeTree I A lam).links.length ≤ 3*I.vertices.length :=
  Nat.le_trans (List.length_filterMap_le ..) (length_bound I A pos)

theorem hybrid_tree (I : Instance V) (fixed : A x = true) (pos : 0 ≤ l)
    (order : l ≤ r) (t : Rat) : (hybrid I A l r t).Tree := by
  have v := hybrid_valid I A pos r t
  refine ⟨v.forest,hybrid_spanning I fixed pos order t,v.distinct,?_⟩
  intro i j e
  rcases hybrid_origin e with h | h
  · exact no_loop (record I A pos).1 h
  exact no_loop (record I A (Rat.le_trans pos order)).1 h

theorem hybrid_size (I : Instance V) (A : V → Bool) (pos : 0 ≤ l)
    (order : l ≤ r) (t : Rat) : (hybrid I A l r t).links.length ≤ 6*I.vertices.length := by
  have a := complete_size I A pos
  have b := complete_size I A (Rat.le_trans pos order)
  obtain ⟨es,eq⟩ := prefix_edges I A l t
  rw [eq,List.length_append] at a
  apply Nat.le_trans (Wood.scan_length ..)
  omega

def chain (I : Instance V) (A : V → Bool) (l r t u : Rat) : List (Wood V) :=
  let f := hybrid I A l r u
  f :: Wood.exchanges I f (hybrid I A l r t)

/-- Lower the switching time from u to t. No block from the first
history before t or from the second history after u is broken. -/
theorem chain_spec (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (clock : 0 ≤ t) (order : t ≤ u) :
    (chain I A l r t u).length ≤ 6*I.vertices.length + 1 ∧
    ∀ w ∈ chain I A l r t u, w.Tree ∧ w.links.length ≤ 6*I.vertices.length ∧
      (∀ z, z ≤ t → ∀ v, Connected w.graph full ((sample I A l z).cell v)) ∧
      (∀ z, u ≤ z → ∀ v, Connected w.graph full ((sample I A r z).cell v)) ∧
      ∀ ⦃i j⦄, w.graph.edge i j →
        I.d i j ≤ prices (run I A l).periods (across i j) + 2 * error I.vertices.length η := by
  have gap := local_gap here pair
  have tree := hybrid_tree I fixed gap.low gap.order
  have size := hybrid_size I A gap.low gap.order
  obtain ⟨_,count,all⟩ := Wood.transition I (tree u) (tree t)
  refine ⟨Nat.succ_le_succ (count ▸ size t),?_⟩
  intro w mem
  have h := all w mem
  refine ⟨h.tree,Nat.le_trans h.size (size u),?_,?_,?_⟩
  · intro z le v
    exact h.block (hybrid_before I A gap.low r (Rat.le_trans le order) v)
      (hybrid_before I A gap.low r le v)
  · intro z le v
    exact h.block (hybrid_after I fixed gap.low gap.order (Rat.le_trans clock order) le v)
      (hybrid_after I fixed gap.low gap.order clock (Rat.le_trans order le) v)
  · intro i j e
    have original : (graph (run I A l).periods).edge i j ∨
        (graph (run I A r).periods).edge i j := (h.origin e).elim hybrid_origin hybrid_origin
    rcases original with a | a
    · rw [(record I A gap.low).1.tight a]
      have hη : 0 ≤ error I.vertices.length η := by
        exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg mesh Rat.natCast_nonneg)
      grind
    exact exchange_cost here pair fixed mesh cover a

end Orienteering.Growth.Param
