import Orienteering.VirtualMenu
import Orienteering.VirtualSplice

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Virtual
variable {H' : Pairs V} {u : V} {X : Region V} {c δ δ' a d e : Rat}


/-- Promotion on the old forest dominates the new reward. Only the
increasing direction is needed, so no upper bound on the merger time
is charged, even when the virtual components span the entire walk. -/
theorem Insert.upper (p : Insert I A H H' x y)
    (h : History I A lam fs s) (fixed : A z) (span : ∀ w, s.rep w = s.rep z) :
    value I (keep I H' fs) ≤ value I (promoted I H H' fs) := by
  have sub (w : V) (m : onPath H w) : onPath H' w ∨ A w = true :=
    ((p.pins w).mpr (.inl (.inr m))).symm
  by_cases same : (seed I H).name x = (seed I H).name y
  · have hh := p.eq
    rw [Wood.add,if_pos same] at hh
    refine (le_promoted (u:=x) (v:=x) p h fixed span ?_).2
    intro D r i j m
    have off : ¬ hits (onPath H) D := by
      rintro ⟨w,k,d⟩
      exact (sub w k).elim (fun e => r.2 ⟨w,e,d⟩)
        (fun e => h.safe e r.1 d)
    rw [outside off m,outside (show ¬ hits (onPath H') D from r.2) m,hh.scan I (links fs)]
    exact ⟨id,fun a => .inl a⟩
  have closed : ∀ e ∈ H, s.rep e.1 = s.rep e.2 :=
    fun e _ => (span e.1).trans (span e.2).symm
  obtain ⟨a,u,v,c,old,new,_,_⟩ := at_prefix p.eq same h closed
    ((span x).trans (span y).symm) []
  rw [List.append_nil] at old new
  exact (le_promoted p h fixed span (lost h sub old new)).2

def extend (H : Pairs V) (x y : V) := H ++ [(x,y)] ++ [(x,y)]

theorem extend_insert (I : Instance V) (m : A x = true ∨ onPath H x) (y : V) :
    Insert I A H (extend H x y) x y := by
  refine ⟨m,?_,?_⟩
  · rw [← seed_append]
    apply same_of_cover
    · intro e me
      rcases List.mem_append.mp me with a | a
      · exact Wood.scan_covers I (Wood.empty V) a
      exact Wood.scan_covers I (Wood.empty V) (List.mem_append.mpr (.inr a))
    intro e me
    exact Wood.scan_covers I (Wood.empty V) (List.mem_append.mpr (.inl me))
  intro w
  have eq : onPath (extend H x y) w ↔ onPath H w ∨ w = x ∨ w = y := by
    simp [extend,onPath,or_and_right,exists_or,or_assoc,or_comm]
  rw [eq]
  grind

theorem extend_anchored (paths : Anchored I A H anchors)
    (conn : ∃ r ∈ anchors, A r ∧ (seed I H).name x = (seed I H).name r)
    (live : A x = true ∨ onPath H x) (y : V) :
    Anchored I A (extend H x y) anchors := by
  have p := extend_insert I live y
  obtain ⟨r,m,fix,h⟩ := conn
  have eq := p.eq.2 (old_skip I _ x y h)
  intro v use
  obtain ⟨e,me,side⟩ := use
  by_cases old : e ∈ H
  · obtain ⟨a,ma,fa,ac⟩ := paths v ⟨_,old,side⟩
    exact ⟨a,ma,fa,p.eq.2 (old_skip I _ x y ac)⟩
  have et : e = (x,y) := by simp [extend,old] at me; exact me
  subst e
  refine ⟨r,m,fix,?_⟩
  have xy : (x,y) ∈ extend H x y := List.mem_append.mpr (.inr (.head _))
  rcases side with rfl|rfl
  · exact eq
  exact (covers I xy).symm.trans eq

end Virtual

end Orienteering.Growth.Completion
