import Orienteering.VirtualAdd
import Orienteering.VirtualStable

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Virtual
variable {b : Wood V} {H' ds qs : Pairs V} {e : V × V} {u : V}


/-- A change to protected edges can delete one real edge. Edges incident
to a pruning rule can only disappear. -/
def Lost (T : Hierarchy V) (E G : Prune.Graph V) (u v : V) :=
  ∀ ⦃D⦄, T.rule D → ∀ ⦃i j⦄, D i →
    (G.edge i j → E.edge i j) ∧ (E.edge i j → G.edge i j ∨ i = u ∨ i = v)

omit [DecidableEq V] in
theorem transfer (loss : Lost T E G u v) (old : Blocks T E U F)
    (root : U x) (safe : Safe T x) (conn : Connected G U full) : Blocks T G U F := by
  induction old with
  | stop => exact .stop _
  | @cut U D M r leaf _ ih =>
    have fresh : Leaf G U D := by
      obtain ⟨i,j,cut,last⟩ := leaf
      obtain ⟨a,b,ab,_⟩ := conn D i x cut.1 trivial root trivial cut.2.2.1 (safe r)
      have one (a b : V) (m : Cut G U D a b) : a = i ∧ b = j :=
        last a b ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,(loss r m.2.2.1).1 m.2.2.2.2⟩
      obtain ⟨rfl,rfl⟩ := one a b ab
      exact ⟨_,_,ab,one⟩
    exact .cut r fresh (ih ⟨root,safe r⟩ (conn.remove fresh.choose_spec.choose_spec))

omit [DecidableEq V] in
theorem mark (loss : Lost T E G u v) (old : Stable T E U) (atV : U v → z = v) :
    Marked (protect T z) G U u := by
  intro D rule leaf
  apply Classical.byContradiction
  intro no
  apply old rule.1
  obtain ⟨a,b,c,uniq⟩ := leaf
  refine ⟨a,b,⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,(loss rule.1 c.2.2.1).1 c.2.2.2.2⟩,?_⟩
  intro i j m
  rcases (loss rule.1 m.2.2.1).2 m.2.2.2.2 with e | rfl | rfl
  · exact uniq i j ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,e⟩
  · exact (no m.2.2.1).elim
  exact (rule.2 (by rw [atV m.1]; exact m.2.2.1)).elim

theorem outside (off : ¬ hits (onPath H) D) (mem : D i) :
    (finish I H fs).graph.edge i j ↔
      (i,j) ∈ accepted I (seed I H) (links fs) ∨ (j,i) ∈ accepted I (seed I H) (links fs) := by
  have a (m : (seed I H).graph.edge i j) := off ⟨i,used m,mem⟩
  have l : (i,j) ∉ (seed I H).links := fun m => a (.inl m)
  have r : (j,i) ∉ (seed I H).links := fun m => a (.inr m)
  simp only [Wood.graph,finish,scan_eq,List.mem_append,List.mem_reverse,l,r,or_false]

theorem lost (h : History I A lam fs s) (sub : ∀ w, onPath H w → onPath H' w ∨ A w = true)
    (old : accepted I (seed I H) (links fs) = es ++ (u,v) :: ds)
    (new : accepted I (seed I H') (links fs) = es ++ ds) :
    Lost (guarded h.hierarchy H') (finish I H fs).graph (finish I H' fs).graph u v := by
  intro D r i j m
  have off : ¬ hits (onPath H) D := by
    rintro ⟨w,k,d⟩
    exact (sub w k).elim (fun e => r.2 ⟨w,e,d⟩) (fun e => h.safe e r.1 d)
  rw [outside off m,outside (show ¬ hits (onPath H') D from r.2) m,old,new]
  simp only [List.mem_append,List.mem_cons,Prod.mk.injEq]
  grind


end Virtual

end Orienteering.Growth.Completion
