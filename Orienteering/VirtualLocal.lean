import Orienteering.VirtualAdd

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


theorem Same.after (eq : Same f w) (I : Instance V) (es : Pairs V) :
    Same (Wood.scan I f es) (Wood.scan I w es) := by
  induction es generalizing f w with
  | nil => exact eq
  | cons e es ih => exact ih (eq.next I e.1 e.2)

theorem append (I : Instance V) (f : Wood V) (es ds : Pairs V) :
    accepted I f (es ++ ds) = accepted I f es ++ accepted I (Wood.scan I f es) ds := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rw [List.cons_append,accepted,accepted,Wood.scan]
    by_cases old : f.name u = f.name v
    · rw [if_pos old,if_pos old,Wood.add,if_pos old,ih]
    rw [if_neg old,if_neg old,List.cons_append,ih]

theorem local_exchange (p : Same b (Wood.add I f x y)) (ne : f.name x ≠ f.name y)
    (col : V → V) (start : ∀ ⦃i j⦄, f.name i = f.name j → col i = col j)
    (mon : ∀ e ∈ es, col e.1 = col e.2)
    (reach : (Wood.scan I f es).name x = (Wood.scan I f es).name y) :
    ∃ a e c, accepted I f es = a ++ e :: c ∧ accepted I b es = a ++ c ∧
      col e.1 = col x ∧ col e.2 = col x ∧ Same (Wood.scan I f es) (Wood.scan I b es) := by
  induction es generalizing f b with
  | nil => exact (ne reach).elim
  | cons edge rest ih =>
    obtain ⟨u,v⟩ := edge
    obtain ⟨first,restOk⟩ := List.forall_mem_cons.mp mon
    change col u = col v at first
    rw [Wood.scan] at reach
    rw [Wood.scan,Wood.scan]
    rw [accepted,accepted]
    by_cases old : f.name u = f.name v
    · have new := p.2 (old_skip I f x y old)
      rw [if_pos old,if_pos new]
      rw [Wood.add,if_pos old] at reach
      rw [Wood.add,if_pos old,Wood.add,if_pos new]
      exact ih p ne start restOk reach
    rw [if_neg old]
    by_cases new : b.name u = b.name v
    · rw [if_pos new]
      have eq := replace p old new
      have hit : col u = col x ∧ col v = col x := by
        rcases (Wood.same I f x y _ _).mp (p.1 new) with e | a | a
        · exact False.elim (old e)
        · exact ⟨start a.1,first.symm.trans (start a.1)⟩
        exact ⟨first.trans (start a.2),start a.2⟩
      rw [show Wood.add I b u v = b by rw [Wood.add,if_pos new]]
      exact ⟨[],(u,v),_,rfl,eq.scan I rest,hit.1,hit.2,Same.after ⟨eq.2,eq.1⟩ I rest⟩
    rw [if_neg new]
    have diff : (Wood.add I f u v).name x ≠ (Wood.add I f u v).name y := by
      intro con
      apply new
      apply p.2
      rw [Wood.same] at con ⊢
      grind
    have next : ∀ ⦃i j⦄, (Wood.add I f u v).name i = (Wood.add I f u v).name j → col i = col j := by
      intro i j m
      rcases (Wood.same I f u v i j).mp m with t | ⟨a,c⟩ | ⟨a,c⟩
      · exact start t
      · exact (start a).trans (first.trans (start c).symm)
      exact (start a).trans (first.symm.trans (start c).symm)
    obtain ⟨a,e,c,eq,eq',tail⟩ := ih ((p.next I u v).trans (commute I f x y u v)) diff next restOk reach
    exact ⟨(u,v)::a,e,c,by rw [eq]; rfl,by rw [eq']; rfl,tail⟩



end Virtual

end Orienteering.Growth.Completion
