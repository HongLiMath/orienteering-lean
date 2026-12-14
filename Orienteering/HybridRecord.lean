import Orienteering.HybridScan

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}


def partialTree (I : Instance V) (A : V → Bool) (lam t : Rat) : Wood V :=
  ⟨(sample I A lam t).rep,links (frames I A lam t)⟩

def completeTree (I : Instance V) (A : V → Bool) (lam : Rat) : Wood V :=
  ⟨(run I A lam).last.rep,edges (run I A lam)⟩

def hybrid (I : Instance V) (A : V → Bool) (l r t : Rat) :=
  Wood.scan I (partialTree I A l t) (completeTree I A r).links

theorem from_history (h : History I A lam fs s) :
    Wood.Valid (V := V) ⟨s.rep,links fs⟩ :=
  ⟨fun e => h.internal_edge e,fun v => h.subtree (current _ _ v),h.forest,h.norepeat⟩

theorem partial_valid (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) (t : Rat) :
    (partialTree I A lam t).Valid := by
  have init : History I A lam [] (start I A lam) := .beginRun pos
  obtain ⟨q,h,rep,_⟩ := initial_history init t (3*I.vertices.length)
  have valid := from_history h
  rw [rep] at valid
  exact valid

theorem complete_valid (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) :
    (completeTree I A lam).Valid := from_history (record I A pos).1

theorem prefix_edges (I : Instance V) (A : V → Bool) (lam t : Rat) :
    ∃ es, (completeTree I A lam).links = (partialTree I A lam t).links ++ es := by
  obtain ⟨fs,eq⟩ := initial_segment I (start I A lam) t (3*I.vertices.length)
  refine ⟨links fs,?_⟩
  change links (simulate I (start I A lam) _).periods = links (initialPart I _ _ _) ++ _
  rw [eq,links,List.filterMap_append]
  rfl

theorem prefix_edges_order (I : Instance V) (A : V → Bool) (lam : Rat) (le : t ≤ u) :
    ∃ es, (partialTree I A lam u).links = (partialTree I A lam t).links ++ es := by
  obtain ⟨fs,eq⟩ := initial_order I (start I A lam) (3*I.vertices.length) le
  refine ⟨links fs,?_⟩
  simp only [partialTree,frames,eq,links,List.filterMap_append]

omit [DecidableEq V] in
theorem Wood.prefix_edge {f b : Wood V} (pref : ∃ es, b.links = f.links ++ es)
    (edge : f.graph.edge i j) : b.graph.edge i j := by
  obtain ⟨es,eq⟩ := pref
  simp only [Wood.graph,eq,List.mem_append] at edge ⊢
  grind

theorem grows (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam) (le : t ≤ u)
    (eq : (sample I A lam t).rep i = (sample I A lam t).rep j) :
    (sample I A lam u).rep i = (sample I A lam u).rep j :=
  Wood.monochrome (partial_valid I A pos t) _ (fun _ _ edge =>
    (partial_valid I A pos u).internal (Wood.prefix_edge (prefix_edges_order I A lam le) edge)) eq

variable {l r : Rat}

theorem hybrid_valid (I : Instance V) (A : V → Bool) (pos : 0 ≤ l) (r t : Rat) :
    (hybrid I A l r t).Valid := (partial_valid I A pos t).scan I _

theorem hybrid_before (I : Instance V) (A : V → Bool) (pos : 0 ≤ l) (r : Rat)
    (le : u ≤ t) (v : V) :
    Connected (hybrid I A l r t).graph full ((sample I A l u).cell v) := by
  apply Wood.connected_more ((partial_valid I A pos u).connected v)
  intro i j ij
  exact Wood.scan_preserves I _ (Wood.prefix_edge (prefix_edges_order I A l le) ij)

theorem hybrid_after (I : Instance V) (fixed : A x = true) (pos : 0 ≤ l) (order : l ≤ r)
    (clock : 0 ≤ t) (le : t ≤ u) (v : V) :
    Connected (hybrid I A l r t).graph full ((sample I A r u).cell v) := by
  let f := partialTree I A l t
  let b := partialTree I A r u
  have a : f.Valid := partial_valid _ _ pos _
  have c : b.Valid := partial_valid _ _ (Rat.le_trans pos order) _
  have refines : ∀ ⦃i j⦄, f.name i = f.name j → b.name i = b.name j := by
    intro i j eq
    exact grows I A (Rat.le_trans pos order) le (pair_test I fixed pos order clock i j eq)
  have same : (Wood.scan I f b.links).part v = (sample I A r u).cell v := by
    funext z
    exact propext (Wood.scan_recovers a c I refines)
  obtain ⟨es,eq⟩ := prefix_edges I A r u
  rw [← same,hybrid,eq,Wood.scan_append]
  exact Wood.connected_more ((a.scan I b.links).connected v)
    (fun _ _ edge => Wood.scan_preserves I _ edge)

theorem hybrid_spanning (I : Instance V) (fixed : A x = true) (pos : 0 ≤ l)
    (order : l ≤ r) (t : Rat) :
    Connected (hybrid I A l r t).graph full full := by
  have a := partial_valid I A pos t
  have b := complete_valid I A (Rat.le_trans pos order)
  have all (z : V) : (completeTree I A r).name z = (completeTree I A r).name x :=
    connected I (Rat.le_trans pos order) fixed z
  have refines : ∀ ⦃i j⦄, (partialTree I A l t).name i = (partialTree I A l t).name j →
      (completeTree I A r).name i = (completeTree I A r).name j :=
    fun i j _ => (all i).trans (all j).symm
  have same : (hybrid I A l r t).part x = full := by
    funext z
    exact propext (iff_of_true ((Wood.scan_recovers a b I refines).mpr (all z)) trivial)
  have h := (hybrid_valid I A pos r t).connected x
  rw [same] at h
  exact h

theorem hybrid_origin (edge : (hybrid I A l r t).graph.edge i j) :
    (graph (run I A l).periods).edge i j ∨ (graph (run I A r).periods).edge i j := by
  rcases Wood.origins edge with old | f | f
  · exact .inl (Wood.prefix_edge (prefix_edges I A l t) old)
  · exact .inr (.inl f)
  exact .inr (.inr f)

end Orienteering.Growth.Param
