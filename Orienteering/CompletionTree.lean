import Orienteering.HybridFind
import Orienteering.GrowthIntegral
import Orienteering.RouteLabels

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

/-- Each virtual edge is scanned in its given orientation. Repeated
occurrences still contribute to the length of H, but the initial
forest needs just a spanning tree of each component. -/
def seed (I : Instance V) (H : Pairs V) := Wood.scan I (Wood.empty V) H
def finish (I : Instance V) (H : Pairs V) (fs : List (Frame V)) :=
  Wood.scan I (seed I H) (links fs)

def onPath (H : Pairs V) : Region V := fun v => ∃ e ∈ H, v = e.1 ∨ v = e.2

theorem seed_valid (I : Instance V) (H : Pairs V) : (seed I H).Valid :=
  (Wood.valid_empty V).scan I H

theorem valid (I : Instance V) (H : Pairs V) (fs : List (Frame V)) :
    (finish I H fs).Valid := (seed_valid I H).scan I (links fs)

theorem initial_edge (e : (seed I H).graph.edge x y) : (x,y) ∈ H ∨ (y,x) ∈ H := by
  rcases Wood.origins e with old | m
  · simp [Wood.empty,Wood.graph] at old
  exact m

theorem used (e : (seed I H).graph.edge x y) : onPath H x := by
  rcases initial_edge e with m | m
  · exact ⟨_,m,.inl rfl⟩
  exact ⟨_,m,.inr rfl⟩

theorem skipped (eq : f.name i = f.name j) (e : (Wood.scan I f es).graph.edge i j) :
    f.graph.edge i j := by
  induction es generalizing f with
  | nil => exact e
  | cons a es ih =>
    obtain ⟨u,v⟩ := a
    rw [Wood.scan] at e
    have h := ih ((Wood.same I f u v i j).mpr (.inl eq)) e
    by_cases b : f.name u = f.name v
    · rw [Wood.add,if_pos b] at h
      exact h
    rw [Wood.next_edge I b] at h
    grind

theorem no_loop (e : (finish I H fs).graph.edge x y) : x ≠ y := by
  rintro rfl
  have h := skipped (f := seed I H) rfl e
  have h' := skipped (f := Wood.empty V) rfl h
  simp [Wood.empty,Wood.graph] at h'

theorem joins (h : History I A lam fs s) (H : Pairs V) (eq : s.rep x = s.rep y) :
    (finish I H fs).name x = (finish I H fs).name y := by
  apply Wood.monochrome (from_history h) _ _ eq
  intro u v uv
  rcases uv with a | b
  · exact Wood.scan_covers I _ a
  exact (Wood.scan_covers I _ b).symm

theorem tree (h : History I A lam fs s) (H : Pairs V) (span : ∀ v, s.rep v = s.rep x) :
    (finish I H fs).Tree := by
  have a := valid I H fs
  refine ⟨a.forest,?_,a.distinct,fun _ _ e => no_loop e⟩
  have same : (finish I H fs).part x = full :=
    funext fun v => propext (iff_of_true (joins h H (span v)) trivial)
  exact same ▸ a.connected x

theorem inside (h : History I A lam fs s) (untouched : ¬ hits (onPath H) (s.cell x)) :
    (finish I H fs).part x = s.cell x := by
  funext v
  apply propext
  refine ⟨fun eq => ?_,fun mem => joins h H mem⟩
  apply Classical.byContradiction
  intro out
  obtain ⟨u,w,⟨_,_,cu,cw,e⟩,_⟩ := (valid I H fs).connected x (s.cell x)
    x v trivial rfl trivial eq rfl out
  rcases Wood.origins e with a | b
  · exact untouched ⟨u,used a,cu⟩
  exact cw ((h.internal_edge b).symm.trans cu)

theorem extend (I : Instance V) (H : Pairs V) (fs gs : List (Frame V)) :
    finish I H (fs ++ gs) = Wood.scan I (finish I H fs) (links gs) := by
  unfold finish links
  rw [List.filterMap_append,Wood.scan_append]

theorem persists (I : Instance V) (H : Pairs V) (fs gs : List (Frame V)) (x : V) :
    Connected (finish I H (fs ++ gs)).graph full ((finish I H fs).part x) := by
  rw [extend]
  exact Wood.connected_more ((valid I H fs).connected x) (fun _ _ e => Wood.scan_preserves I _ e)

theorem different (h : History I A lam fs s)
    (e : (finish I H (fs ++ gs)).graph.edge x y) (real : (seed I H).name x ≠ (seed I H).name y)
    (cross : s.rep x ≠ s.rep y) : (finish I H fs).name x ≠ (finish I H fs).name y := by
  rw [extend] at e
  intro same
  rcases Wood.origins (skipped same e) with a | b
  · exact real ((seed_valid I H).internal a)
  exact cross (h.internal_edge b)

end Orienteering.Growth.Completion
