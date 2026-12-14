import Orienteering.VirtualLocal
import Orienteering.VirtualClock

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


theorem at_prefix (p : Same (seed I H') (Wood.add I (seed I H) x y))
    (ne : (seed I H).name x ≠ (seed I H).name y)
    (h : History I A lam fs q) (closed : ∀ e ∈ H, q.rep e.1 = q.rep e.2)
    (eq : q.rep x = q.rep y) (gs : List (Frame V)) :
    ∃ a u v c, accepted I (seed I H) (links (fs ++ gs)) = a ++ (u,v) :: c ∧
      accepted I (seed I H') (links (fs ++ gs)) = a ++ c ∧
      q.rep u = q.rep x ∧ q.rep v = q.rep x := by
  have start : ∀ ⦃i j⦄, (seed I H).name i = (seed I H).name j → q.rep i = q.rep j := by
    intro i j a
    refine Wood.monochrome (seed_valid I H) _ ?_ a
    intro u v e
    rcases initial_edge e with m | m
    · exact closed _ m
    exact (closed _ m).symm
  obtain ⟨a,⟨u,v⟩,c,old,new,one,two,same⟩ := local_exchange (es := links fs) p ne q.rep start
    (fun e m => h.internal_edge (.inl m)) (joins h H eq)
  have all : links (fs ++ gs) = links fs ++ links gs := List.filterMap_append
  refine ⟨a,u,v,c ++ accepted I (finish I H' fs) (links gs),?_,?_,one,two⟩
  · rw [all,append,old,same.scan I (links gs),List.append_assoc,List.cons_append]
    rfl
  rw [all,append,new,List.append_assoc]
  rfl

/-- Changing the realization is allowed. Only the component relation
and the new set of vertices will be used. -/
structure Insert (I : Instance V) (A : V → Bool) (H H' : Pairs V) (x y : V) : Prop where
  attach : A x = true ∨ onPath H x
  eq : Same (seed I H') (Wood.add I (seed I H) x y)
  pins : ∀ w, A w = true ∨ onPath H' w ↔ (A w = true ∨ onPath H w) ∨ w = y

def OnTime (A : V → Bool) (H : Pairs V) (q : State V) (v : V) :=
  ∃ z, (A z = true ∨ onPath H z) ∧ q.rep v = q.rep z

theorem locate (p : Insert I A H H' x y) (nonneg : 0 ≤ lam) (pos : 0 ≤ t)
    (closed : ∀ e ∈ H, (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (eq : (sample I A lam t).rep x = (sample I A lam t).rep y) :
    let fs := (run I A lam).periods
    let h := (record I A nonneg).1
    ∃ u v, Lost (guarded h.hierarchy H') (finish I H fs).graph (finish I H' fs).graph u v ∧
      OnTime A H' (sample I A lam t) v := by
  have sub (w : V) (m : onPath H w) : onPath H' w ∨ A w = true :=
    ((p.pins w).mpr (.inl (.inr m))).symm
  have hit := (p.pins x).mpr (.inl p.attach)
  let fs := (run I A lam).periods
  by_cases same : (seed I H).name x = (seed I H).name y
  · have h := p.eq
    rw [Wood.add,if_pos same] at h
    refine ⟨x,x,?_,x,hit,rfl⟩
    intro D r i j m
    have off : ¬ hits (onPath H) D := by
      rintro ⟨w,k,d⟩
      exact (sub w k).elim (fun e => r.2 ⟨w,e,d⟩)
        (fun e => (record I A nonneg).1.safe e r.1 d)
    rw [outside off m,outside (show ¬ hits (onPath H') D from r.2) m,h.scan I (links fs)]
    exact ⟨id,fun a => .inl a⟩
  obtain ⟨pre,post,q,split,hp,r,_,_⟩ := sample_split I A nonneg pos
  rw [← r] at closed eq
  obtain ⟨a,u,v,c,old,new,_,same⟩ := at_prefix p.eq same hp closed eq post
  rw [← split] at old new
  exact ⟨u,v,lost (record I A nonneg).1 sub old new,x,hit,by rw [← r]; exact same⟩


end Virtual

end Orienteering.Growth.Completion
