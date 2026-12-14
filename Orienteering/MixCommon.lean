import Orienteering.MixClock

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


/-- A common block that no virtual edge leaves is connected for
every switching time, including switches inside a tie. -/
def Closed (H : Pairs V) (B : Region V) :=
  ∀ e ∈ H, B e.1 ↔ B e.2

omit [DecidableEq V] in
theorem Closed.inside (s : Prune.Sub (onPath H) B) : Closed H B :=
  fun _ m => iff_of_true (s ⟨_,m,.inl rfl⟩) (s ⟨_,m,.inr rfl⟩)

omit [DecidableEq V] in
theorem Closed.outside (s : ¬ hits (onPath H) B) : Closed H B :=
  fun e m => iff_of_false (fun p => s ⟨_,⟨e,m,.inl rfl⟩,p⟩) (fun p => s ⟨_,⟨e,m,.inr rfl⟩,p⟩)

theorem parts (h : History I A lam fs s) (b : Block fs s B) :
    ∃ pre post q x, fs = pre ++ post ∧ History I A lam pre q ∧ B = q.cell x := by
  rcases b with ⟨d,m,v,rfl⟩ | ⟨v,rfl⟩
  · obtain ⟨a,c,e,k⟩ := prefix_history h m
    exact ⟨_,_,_,v,e,k,rfl⟩
  exact ⟨_,[],_,v,(List.append_nil _).symm,h,rfl⟩

theorem covered_by (h : History I A lam pre q) (H : Pairs V) (ds : List (Frame V))
    (e : q.rep i = q.rep j) :
    (finish I H (ds ++ pre)).name i = (finish I H (ds ++ pre)).name j := by
  refine Wood.monochrome (from_history h) _ ?_ e
  intro u v edge
  rw [extend]
  rcases edge with m | m
  · exact Wood.scan_covers _ _ m
  exact (Wood.scan_covers _ _ m).symm

theorem cell_at (h : History I A lam pre q) (closed : Closed H (q.cell x))
    (inD : ∀ ⦃i j⦄, (graph ds).edge i j → (q.cell x i ↔ q.cell x j)) :
    (finish I H (ds ++ pre)).part x = q.cell x := by
  funext v
  apply propext
  refine ⟨fun eq => ?_,fun a => covered_by h _ _ a⟩
  apply Classical.byContradiction
  intro out
  obtain ⟨i,j,⟨_,_,ci,cj,e⟩,_⟩ := (valid I H (ds ++ pre)).connected x (q.cell x)
    x v trivial rfl trivial eq rfl out
  rcases Wood.origins e with a | b
  · rcases initial_edge a with m | m
    · exact cj ((closed _ m).mp ci)
    exact cj ((closed _ m).mpr ci)
  have same : q.cell x i ↔ q.cell x j := by
    have both : (graph ds).edge i j ∨ (graph pre).edge i j := by
      simp only [links,List.filterMap_append,List.mem_append,graph] at b ⊢
      grind
    rcases both with c | c
    · exact inD c
    simp only [State.cell,h.internal_edge c]
  exact cj (same.mp ci)

theorem common (a : History I A l fs s) (b : History I A r gs q)
    (init : ds <+: fs) (left : Block fs s B) (right : Block gs q B) (closed : Closed H B) :
    Connected (finish I H (ds ++ gs)).graph full B := by
  obtain ⟨p,t,c,x,e,m,d⟩ := parts a left
  have pref : p <+: fs := ⟨_,e.symm⟩
  rcases List.prefix_or_prefix_of_prefix pref init with ⟨f,a⟩ | a
  · rw [← a,List.append_assoc,d]
    have eq : (finish I H p).part x = c.cell x := by
      have cl : Closed H (c.cell x) := d ▸ closed
      exact cell_at (ds := []) m cl (by simp [graph,links])
    rw [← eq]
    exact persists I H p (f ++ gs) x
  obtain ⟨u,v,w,y,eq,k,D⟩ := parts b right
  rw [eq,← List.append_assoc,D]
  have cl : Closed H (w.cell y) := D ▸ closed
  have sub : ∀ ⦃i j⦄, (graph ds).edge i j → (w.cell y i ↔ w.cell y j) := by
    intro i j ij
    have same := prefix_internal m a ij
    rw [← D,d]
    simp only [State.cell,same]
  rw [← cell_at k cl sub]
  exact persists I H (ds ++ u) v y


end Mix

end Orienteering.Growth.Completion
