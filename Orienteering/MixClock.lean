import Orienteering.MixGroups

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


def spliceTree (I : Instance V) (A : V → Bool) (H : Pairs V) (l r t : Rat) :=
  finish I H (frames I A l t ++ (run I A r).periods)

theorem prefix_internal (h : History I A lam fs s) (p : pre <+: fs) :
    ∀ ⦃i j⦄, (graph pre).edge i j → s.rep i = s.rep j := by
  obtain ⟨post,rfl⟩ := p
  intro i j e
  apply h.internal_edge
  simp only [graph,links,List.filterMap_append,List.mem_append] at e ⊢
  grind

theorem prefix_later (h : History I A lam fs s) (g : History I A lam pre q)
    (p : pre <+: fs) : Later q s :=
  fun _ _ a => Wood.monochrome (from_history g) _ (fun _ _ e => prefix_internal h p e) a

theorem initial (I : Instance V) (A : V → Bool) (pos : 0 ≤ l) (t : Rat) :
    frames I A l t <+: (run I A l).periods ∧
    ∃ q, History I A l (frames I A l t) q ∧ q.rep = (sample I A l t).rep := by
  have h : History I A l [] (start I A l) := .beginRun pos
  obtain ⟨s,c,p,_⟩ := initial_history h t (3*I.vertices.length)
  obtain ⟨rest,eq⟩ := initial_segment I (start I A l) t (3*I.vertices.length)
  exact ⟨⟨rest,eq.symm⟩,s,c,p⟩

theorem before (H : Pairs V) (pos : 0 ≤ l) (r : Rat) (m : d ∈ (run I A l).periods)
    (le : Later d.before (sample I A l t)) : Aligned I H d.before (spliceTree I A H l r t) := by
  obtain ⟨p,q,h,eq⟩ := initial I A pos t
  obtain ⟨pre,post,split,g⟩ := prefix_history (record I A pos).1 m
  have a : pre <+: (run I A l).periods := ⟨post,split.symm⟩
  unfold spliceTree
  rcases List.prefix_or_prefix_of_prefix a p with ⟨rest,b⟩ | b
  · rw [← b,List.append_assoc]
    exact alignment I H (fun _ _ t => joins g H t) (fun _ _ e => g.internal_edge e) _
  apply alignment I H _ (fun _ _ e => prefix_internal g b e)
  intro i j e
  exact joins h H (by change q.rep i = q.rep j; rw [eq]; exact le e)

theorem after (H : Pairs V) (fixed : A x = true) (pos : 0 ≤ l) (order : l ≤ r)
    (clock : 0 ≤ t) (m : d ∈ (run I A r).periods)
    (le : Later (sample I A r t) d.before) : Aligned I H d.before (spliceTree I A H l r t) := by
  obtain ⟨_,q,h,eq⟩ := initial I A pos t
  obtain ⟨pre,post,split,g⟩ := prefix_history (record I A (Rat.le_trans pos order)).1 m
  unfold spliceTree
  rw [split,← List.append_assoc]
  apply added g
  intro i j e
  have same := h.internal_edge e
  rw [eq] at same
  exact le (pair_test I fixed pos order clock i j same)

theorem around (fixed : A x = true) (pos : 0 ≤ l) (order : l ≤ r)
    (clock : 0 ≤ t) (le : t ≤ u)
    (mix : Wood.Between (spliceTree I A H l r u) (spliceTree I A H l r t) w) :
    (∀ d ∈ (run I A l).periods, Later d.before (sample I A l t) → Aligned I H d.before w) ∧
    (∀ d ∈ (run I A r).periods, Later (sample I A r u) d.before → Aligned I H d.before w) :=
  ⟨fun _ m k => along (before H pos r m (fun _ _ e => grows I A pos le (k e))) (before H pos r m k) mix,
   fun _ m k => along (after H fixed pos order (Rat.le_trans clock le) m k)
     (after H fixed pos order clock m
       (fun _ _ e => k (grows I A (Rat.le_trans pos order) le e))) mix⟩


end Mix

end Orienteering.Growth.Completion
