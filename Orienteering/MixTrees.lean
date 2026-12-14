import Orienteering.MixCommon

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}


theorem spanning (H : Pairs V) (fixed : A x = true) (pos : 0 ≤ r) (l t : Rat) :
    (spliceTree I A H l r t).Tree := by
  have h := valid I H (frames I A l t ++ (run I A r).periods)
  refine ⟨h.forest,?_,h.distinct,fun _ _ e => Completion.no_loop e⟩
  have eq : (spliceTree I A H l r t).part x = full :=
    funext fun v => propext (iff_of_true
      (covered_by (record I A pos).1 H _ (connected I pos fixed v)) trivial)
  have c : Connected (spliceTree I A H l r t).graph full ((spliceTree I A H l r t).part x) := h.connected x
  rw [eq] at c
  exact c

theorem size (I : Instance V) (A : V → Bool) (H : Pairs V) (pos : 0 ≤ l) (order : l ≤ r)
    (t : Rat) : (spliceTree I A H l r t).links.length ≤ H.length + 6*I.vertices.length := by
  have a : (seed I H).links.length ≤ H.length := by
    simpa [Wood.empty,seed] using Wood.scan_length I (Wood.empty V) H
  have first := length_bound I A pos
  have second := length_bound I A (Rat.le_trans pos order)
  obtain ⟨ds,split⟩ := (initial I A pos t).1
  rw [← split,List.length_append] at first
  refine Nat.le_trans (Wood.scan_length ..) (Nat.add_le_add a ?_)
  refine Nat.le_trans (List.length_filterMap_le ..) ?_
  rw [List.length_append]
  omega

theorem origin (edge : (spliceTree I A H l r t).graph.edge i j)
    (real : (seed I H).name i ≠ (seed I H).name j) :
    (graph (run I A l).periods).edge i j ∨ (graph (run I A r).periods).edge i j := by
  rw [spliceTree,extend] at edge
  rcases Wood.origins edge with old | g
  · rcases Wood.origins old with e | h
    · exact False.elim (real ((seed_valid I H).internal e))
    exact .inl (Wood.prefix_edge (prefix_edges I A l t) h)
  exact .inr g

structure Seeded (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (ε : Rat)
    (w : Wood V) : Prop where
  virtual : ∀ ⦃i j⦄, (seed I H).graph.edge i j → w.graph.edge i j
  internal : ∀ ⦃i j⦄, w.graph.edge i j → (seed I H).name i = (seed I H).name j →
    (seed I H).graph.edge i j
  tight : ∀ ⦃i j⦄, w.graph.edge i j → (seed I H).name i ≠ (seed I H).name j →
    I.d i j ≤ prices fs (across i j) + ε

theorem seeded (here : job I A ∈ js) (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (mix : Wood.Between (spliceTree I A H l r u) (spliceTree I A H l r t) w) :
    Seeded I H (run I A l).periods (2*error I.vertices.length η) w := by
  refine ⟨fun _ _ e => mix.common (Wood.scan_preserves I _ e) (Wood.scan_preserves I _ e),?_,?_⟩
  · intro i j e eq
    exact (mix.origin e).elim (fun a => skipped eq a) (fun a => skipped eq a)
  intro i j e diff
  have edges := (mix.origin e).elim (fun a => origin a diff) (fun a => origin a diff)
  rcases edges with a | a
  · rw [(record I A (local_gap here pair).low).1.tight a]
    have hη : 0 ≤ error I.vertices.length η :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg mesh Rat.natCast_nonneg)
    grind
  exact exchange_cost here pair fixed mesh cover a

theorem holds (pos : 0 ≤ l) (order : l ≤ r)
    (mix : Wood.Between (spliceTree I A H l r u) (spliceTree I A H l r t) w)
    (both : joint (run I A l).periods (run I A l).last
      (run I A r).periods (run I A r).last B) (cl : Closed H B) :
    Connected w.graph full B := by
  have a := (record I A pos).1
  have b := (record I A (Rat.le_trans pos order)).1
  exact mix.block (common a b (initial I A pos u).1 both.1 both.2 cl)
    (common a b (initial I A pos t).1 both.1 both.2 cl)


end Mix

end Orienteering.Growth.Completion
