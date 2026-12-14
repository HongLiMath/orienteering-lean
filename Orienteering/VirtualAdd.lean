import Orienteering.VirtualOrder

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


omit [DecidableEq V] in
theorem Coarser.trans (h : Coarser f b) (k : Coarser b w) : Coarser f w :=
  fun _ _ m => k (h m)

omit [DecidableEq V] in
theorem Same.trans (h : Same f b) (k : Same b w) : Same f w :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem Coarser.extend (h : Coarser f b) (I : Instance V) (p : b.name x = b.name y) :
    Coarser (Wood.add I f x y) b := by
  intro i j m
  rcases (Wood.same I f x y i j).mp m with old | ⟨a,c⟩ | ⟨a,c⟩
  · exact h old
  · exact (h a).trans (p.trans (h c).symm)
  exact (h a).trans (p.symm.trans (h c).symm)

theorem join (I : Instance V) (f : Wood V) (x y : V) :
    (Wood.add I f x y).name x = (Wood.add I f x y).name y :=
  (Wood.same I f x y _ _).mpr (.inr (.inl ⟨rfl,rfl⟩))

theorem commute (I : Instance V) (f : Wood V) (x y u v : V) :
    Same (Wood.add I (Wood.add I f x y) u v) (Wood.add I (Wood.add I f u v) x y) := by
  have step (a b c d : V) :
      Coarser (Wood.add I (Wood.add I f a b) c d) (Wood.add I (Wood.add I f c d) a b) :=
    (((old_skip I f c d).trans (old_skip I _ a b)).extend I (join I _ a b)).extend I
      (old_skip I _ a b (join I f c d))
  exact ⟨step x y u v,step u v x y⟩

theorem replace (p : Same b (Wood.add I f x y)) (old : f.name u ≠ f.name v)
    (new : b.name u = b.name v) : Same b (Wood.add I f u v) := by
  have flip : (Wood.add I f u v).name x = (Wood.add I f u v).name y := by
    have m := (Wood.same I f x y u v).mp (p.1 new)
    rw [Wood.same]
    grind
  exact ⟨p.1.trans ((old_skip I _ _ _).extend I flip),
    ((old_skip I f x y).trans p.2).extend I new⟩

/-- The first real edge skipped after inserting a virtual edge. The
suffix has exactly the same accepted occurrences in exactly the same order. -/
theorem exchange (p : Same b (Wood.add I f x y)) (ne : f.name x ≠ f.name y)
    (reach : (Wood.scan I f es).name x = (Wood.scan I f es).name y) :
    ∃ a e c, accepted I f es = a ++ e :: c ∧ accepted I b es = a ++ c := by
  induction es generalizing f b with
  | nil => exact (ne reach).elim
  | cons edge rest ih =>
    obtain ⟨u,v⟩ := edge
    rw [Wood.scan] at reach
    rw [accepted,accepted]
    by_cases old : f.name u = f.name v
    · have new := p.2 (old_skip I f x y old)
      rw [if_pos old,if_pos new]
      rw [Wood.add,if_pos old] at reach
      exact ih p ne reach
    rw [if_neg old]
    by_cases new : b.name u = b.name v
    · rw [if_pos new]
      exact ⟨[],(u,v),_,rfl,(replace p old new).scan I rest⟩
    rw [if_neg new]
    have diff : (Wood.add I f u v).name x ≠ (Wood.add I f u v).name y := by
      intro con
      apply new
      apply p.2
      rw [Wood.same] at con ⊢
      grind
    obtain ⟨a,e,c,eq,eq'⟩ := ih ((p.next I u v).trans (commute I f x y u v)) diff reach
    exact ⟨(u,v)::a,e,c,by rw [eq]; rfl,by rw [eq']; rfl⟩

theorem seed_append (I : Instance V) (H : Pairs V) (x y : V) :
    seed I (H ++ [(x,y)]) = Wood.add I (seed I H) x y := by
  rw [seed,Wood.scan_append]
  rfl


end Virtual

end Orienteering.Growth.Completion
