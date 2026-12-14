import Orienteering.HybridFind

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

namespace Wood
variable {f b : Wood V} {p q a c y : V} {D J K : Region V}

section
omit [DecidableEq V]

variable {E G : Prune.Graph V}

theorem restrict_exit (e : Exit E full J p q) (dp : D p) (dq : D q) :
    Exit E D J p q := by
  refine ⟨⟨dp,dq,e.1.2.2⟩,?_⟩
  exact fun u v t => e.2 u v ⟨trivial,trivial,t.2.2⟩

theorem full_iff : Connected E full D ↔ Connected E D full := by
  constructor
  · intro h S i j _u _ _v _ a b
    obtain ⟨p,q,⟨_,_,x,y,pq⟩,dp,dq⟩ := h S i j trivial _u trivial _v a b
    exact ⟨p,q,⟨dp,dq,x,y,pq⟩,trivial,trivial⟩
  · intro h S i j _ di _ dj a b
    obtain ⟨p,q,⟨dp,dq,x,y,pq⟩,_,_⟩ := h S i j di trivial dj trivial a b
    exact ⟨p,q,⟨trivial,trivial,x,y,pq⟩,dp,dq⟩

/-- A common connected set that straddles the deleted edge must contain
both endpoints of that edge. Its connectivity in the target tree forces
it to contain both endpoints of the inserted edge as well. -/
theorem preserve (del : Exit f.graph full J i j) (ins : Exit G full J p q)
    (same : InsideEq f.graph G full J) (target : Exit b.graph full K p q)
    (cross : ¬ (K i ↔ K j))
    (old : Connected f.graph full D) (goal : Connected b.graph full D) :
    Connected G full D := by
  by_cases spans : ∃ u v, D u ∧ D v ∧ J u ∧ ¬ J v
  · obtain ⟨u,v,du,dv,ju,jv⟩ := spans
    obtain ⟨di,dj⟩ := del.hits old trivial du ju trivial dv jv
    have bothEnds : D p ∧ D q := by
      by_cases ki : K i
      · exact target.hits goal trivial di ki trivial dj (fun kj => cross (iff_of_true ki kj))
      exact target.hits goal trivial dj
        (Classical.byContradiction fun kj => cross (iff_of_false ki kj)) trivial di ki
    obtain ⟨dp,dq⟩ := bothEnds
    exact full_iff.mpr (relink_connected ⟨i,j,restrict_exit del di dj⟩ (full_iff.mp old)
      (restrict_exit ins dp dq) (fun _ _ _ _ => same trivial trivial))
  apply same.conn old
  intro u v _ _ du dv
  exact ⟨fun ju => Classical.byContradiction fun jv => spans ⟨u,v,du,dv,ju,jv⟩,
    fun jv => Classical.byContradiction fun ju => spans ⟨v,u,dv,du,jv,ju⟩⟩

/-- The transition invariant is quantified over all vertex sets.
It can be specialized to the actual pruning blocks after the run. -/
structure Move (f g b : Wood V) (p q : V) : Prop where
  tree : Tree g
  inserted : g.graph.edge p q
  retain : ∀ ⦃u v⦄, f.graph.edge u v → b.graph.edge u v → g.graph.edge u v
  only : ∀ ⦃u v⦄, g.graph.edge u v → (plus f.graph p q).edge u v
  keep : ∀ ⦃D⦄, Connected f.graph full D → Connected b.graph full D → Connected g.graph full D
  size : g.links.length ≤ f.links.length

end

end Wood

end Orienteering.Growth.Param
