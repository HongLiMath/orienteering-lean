import Orienteering.GrowthBlocks
import Orienteering.Relink

namespace Orienteering.Growth
open Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


def links (fs : List (Frame V)) : Pairs V :=
  fs.filterMap fun f =>
    match f.move.2 with
    | .join x y => some (x,y)
    | .deactivate _ => none

def graph (fs : List (Frame V)) : Graph V where
  edge i j := (i,j) ∈ links fs ∨ (j,i) ∈ links fs
  symm := Or.symm

section
omit [DecidableEq V]

theorem links_next (fs : List (Frame V)) (s : State V) (t : Rat) (x y : V) :
    links (fs ++ [⟨s,t,.join x y⟩]) = links fs ++ [(x,y)] := by
  simp [links]

theorem links_expiry (fs : List (Frame V)) (s : State V) (t : Rat) (x : V) :
    links (fs ++ [⟨s,t,.deactivate x⟩]) = links fs := by
  simp [links]

theorem graph_expiry (fs : List (Frame V)) (s : State V) (t : Rat) (x : V) :
    graph (fs ++ [⟨s,t,.deactivate x⟩]) = graph fs := by
  simp only [graph,links_expiry]

theorem graph_next (fs : List (Frame V)) (s : State V) (t : Rat) (x y u v : V) :
    (graph (fs ++ [⟨s,t,.join x y⟩])).edge u v ↔
      (graph fs).edge u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  simp [graph,links_next]
  grind

theorem old_edge (f : Frame V) (e : (graph fs).edge x y) :
    (graph (fs ++ [f])).edge x y := by
  obtain ⟨s,t,k⟩ := f
  cases k with
  | join => exact (graph_next ..).mpr (.inl e)
  | deactivate => rw [graph_expiry]; exact e

theorem old_connected (f : Frame V) (c : Connected (graph fs) full D) :
    Connected (graph (fs ++ [f])) full D := by
  intro B u v hu du hv dv bu bv
  obtain ⟨i,j,⟨a,b,d,e,g⟩,p,q⟩ := c B u v hu du hv dv bu bv
  exact ⟨i,j,⟨a,b,d,e,old_edge _ g⟩,p,q⟩

end

theorem History.internal_edge (h : History I A lam fs s) (e : (graph fs).edge x y) :
    s.rep x = s.rep y := by
  induction h with
  | beginRun => simp [graph,links] at e
  | @event fs s o prev ok ih =>
    obtain ⟨t,m⟩ := o
    cases m with
    | deactivate => rw [graph_expiry] at e; exact ih e
    | join i j =>
      rcases (graph_next ..).mp e with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact coarser _ _ _ (ih old)
      · exact (joined ..).mpr (.inr (.inl ⟨rfl,rfl⟩))
      · exact (joined ..).mpr (.inr (.inr ⟨rfl,rfl⟩))

theorem History.norepeat (h : History I A lam fs s) : NoRepeat (links fs) := by
  induction h with
  | beginRun => exact .nil
  | @event fs s o prev ok ih =>
    obtain ⟨t,m⟩ := o
    cases m with
    | deactivate => rw [links_expiry]; exact ih
    | join x y =>
      have ne := (edge_time (chosen_link ok)).1
      rw [links_next,NoRepeat,List.pairwise_append]
      refine ⟨ih,by simp,?_⟩
      intro a ma b mb
      have eq : s.rep a.1 = s.rep a.2 := prev.internal_edge (.inl ma)
      simp only [List.mem_singleton] at mb
      subst b
      grind

theorem History.forest (h : History I A lam fs s) : Forest (graph fs) full := by
  induction h with
  | beginRun =>
    intro B D _ _ _ i j u v _ _ _ _ _ _ _ _ ij
    simp [graph,links] at ij
  | @event fs s o prev ok ih =>
    obtain ⟨t,m⟩ := o
    cases m with
    | deactivate => rw [graph_expiry]; exact ih
    | join x y =>
      have ne := (edge_time (chosen_link ok)).1
      apply relink_forest ih (J := s.cell x) (x := x) (y := y)
      · refine ⟨⟨trivial,trivial,rfl,Ne.symm ne,(graph_next ..).mpr (.inr (.inl ⟨rfl,rfl⟩))⟩,?_⟩
        rintro u v ⟨_,_,ux,vx,e⟩
        rcases (graph_next ..).mp e with old | eq | ⟨rfl,rfl⟩
        · exact (vx ((prev.internal_edge old).symm.trans ux)).elim
        · exact eq
        · exact (vx rfl).elim
      · intro u v _ _ same
        rw [graph_next]
        unfold State.cell at same
        grind

theorem History.subtree (h : History I A lam fs s) (b : Block fs s D) :
    Connected (graph fs) full D := by
  induction h generalizing D with
  | beginRun =>
    rcases b with m | ⟨v,rfl⟩
    · simp [Before] at m
    intro B i j _ hi _ hj bi bj
    have e : i = j := Eq.trans hi (Eq.symm hj)
    exact (bj (e ▸ bi)).elim
  | @event fs s o prev ok ih =>
    rcases b with b | ⟨v,rfl⟩
    · exact old_connected _ (ih ((before_next ..).mp b))
    rcases cell_kinds I s o v with eq | ⟨i,j,e,eq⟩
    · rw [eq]; exact old_connected _ (ih (current ..))
    rw [eq]
    obtain ⟨t,m⟩ := o
    cases e
    exact Connected.mergeAlong (old_connected _ (ih (current ..)))
      (old_connected _ (ih (current ..))) (x := i) (y := j)
      trivial trivial rfl rfl ((graph_next ..).mpr (.inr (.inl ⟨rfl,rfl⟩)))

theorem spanning (I : Instance V) (pos : 0 ≤ lam) (fixed : A x = true) :
    let r := run I A lam
    Forest (graph r.periods) full ∧ Connected (graph r.periods) full full ∧
      NoRepeat (edges r) ∧ ∀ D, Block r.periods r.last D → Connected (graph r.periods) full D := by
  have h := (record I A pos).1
  have eq : (run I A lam).last.cell x = full := by
    funext v
    exact propext (iff_of_true (connected I pos fixed v) trivial)
  refine ⟨h.forest,?_,h.norepeat,fun _ => h.subtree⟩
  have tree := h.subtree (current _ _ x)
  rw [eq] at tree
  exact tree

end Orienteering.Growth
