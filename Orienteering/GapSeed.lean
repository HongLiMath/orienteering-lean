import Orienteering.EulerWalk
import Orienteering.CompletionTree

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

namespace Gap
open Growth.Completion Growth.Param Prune Euler
variable {a b u v : V} {e : V × V} {xs ys : List V} {D : Region V}


abbrev Link (I : Instance V) (es : Pairs V) (x y : V) :=
  (seed I es).name x = (seed I es).name y

theorem at_edge (I : Instance V) (m : e ∈ es) : Link I es e.1 e.2 :=
  Wood.scan_covers I _ m

theorem cut (h : Link I es x y) (dx : D x) (dy : ¬ D y) :
    ∃ u v, D u ∧ ¬ D v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es) := by
  obtain ⟨u,v,⟨_,_,a,b,e⟩,_⟩ := (seed_valid I es).connected y D x y
    trivial h trivial rfl dx dy
  exact ⟨u,v,a,b,initial_edge e⟩

theorem lift (h : Link I es x y) (ok : ∀ e ∈ es, Link I ds e.1 e.2) :
    Link I ds x y := by
  apply Wood.monochrome (seed_valid I es) _ _ h
  intro u v e
  rcases initial_edge e with m | m
  · exact ok _ m
  exact (ok _ m).symm

theorem in_edges (h : Link I es x y) (ne : x ≠ y) : onPath es x := by
  obtain ⟨u,v,eq,_,uv | vu⟩ := cut h (D := fun w => w = x) rfl (Ne.symm ne)
  · exact ⟨_,uv,.inl eq.symm⟩
  exact ⟨_,vu,.inr eq.symm⟩

def takeable (I : Instance V) (es : Pairs V) (x y : V) (e : V × V) :=
  incident x e && decide (Link I (es.erase e) (Euler.other x e) y)

/-- Delete all edges incident to x just for this reachability test.
The first edge leaving the remaining component of y must lead to x. -/
theorem takeable_exists (h : Link I es x y) (ne : x ≠ y) :
    ∃ e ∈ es, takeable I es x y e := by
  let tail := es.filter (fun e => !incident x e)
  have none : ¬ Link I tail x y := by
    intro reach
    obtain ⟨e,m,hit⟩ := in_edges reach ne
    have test : incident x e := decide_eq_true hit
    have no := (List.mem_filter.mp m).2
    simp [test] at no
  obtain ⟨u,v,yes,no,edge⟩ := cut (D := fun v => Link I tail v y) (Eq.symm h) rfl none
  have ux : u ≠ x := fun eq => none (eq ▸ yes)
  have vx : v = x := by
    apply Classical.byContradiction
    intro n
    have uv : Link I tail u v := by
      rcases edge with m | m
      · exact at_edge (e := (u,v)) I (List.mem_filter.mpr ⟨m,by simp [incident,Ne.symm ux,Ne.symm n]⟩)
      exact (at_edge (e := (v,u)) I (List.mem_filter.mpr ⟨m,by simp [incident,Ne.symm ux,Ne.symm n]⟩)).symm
    exact no (uv.symm.trans yes)
  subst v
  have ok (e : V × V) (hit : incident x e) (toU : Euler.other x e = u) :
      takeable I es x y e := by
    apply (Bool.and_eq_true ..).mpr
    refine ⟨hit,decide_eq_true ?_⟩
    rw [toU]
    apply lift yes
    intro d md
    obtain ⟨m,n⟩ := List.mem_filter.mp md
    have ne' : d ≠ e := by intro eq; subst d; simp [hit] at n
    exact at_edge I ((List.mem_erase_of_ne ne').mpr m)
  rcases edge with m | m
  · exact ⟨_,m,ok _ (by simp [incident]) (by simp [Euler.other,Ne.symm ux])⟩
  exact ⟨_,m,ok _ (by simp [incident]) (by simp [Euler.other])⟩


end Gap

end Orienteering.Discount
