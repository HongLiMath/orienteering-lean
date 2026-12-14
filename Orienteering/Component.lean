import Orienteering.Pruning

namespace Orienteering.Prune
variable {V : Type} {E : Graph V} {U A S B : Region V} {T : Hierarchy V} {x y : V}

def outside (S : Region V) : Region V := fun v => ¬ S v

theorem Exit.flip (he : Exit E U S x y) : Exit E U (outside S) y x := by
  obtain ⟨ux,uy,sx,sy,xy⟩ := he.1
  refine ⟨⟨uy,ux,sy,fun h => h sx,E.symm xy⟩,?_⟩
  rintro i j ⟨ui,uj,ni,nj,ij⟩
  exact (he.2 j i ⟨uj,ui,Classical.byContradiction nj,ni,E.symm ij⟩).symm

theorem Exit.connected (he : Exit E U S x y) (whole : Connected E U full) :
    Connected E U S := by
  intro D a b ua sa ub sb da db
  obtain ⟨p,q,⟨hp,hq,dp,dq,pq⟩,_,_⟩ := whole.remove he.flip D a b
    ⟨ua,fun h => h sa⟩ trivial ⟨ub,fun h => h sb⟩ trivial da db
  exact ⟨p,q,⟨hp.1,hq.1,dp,dq,pq⟩,Classical.byContradiction hp.2,Classical.byContradiction hq.2⟩

/-- Reachability in the graph induced by U. -/
inductive Reach (E : Graph V) (U : Region V) (x : V) : V → Prop where
  | base : U x → Reach E U x x
  | step {p q} : Reach E U x p → U q → E.edge p q → Reach E U x q

theorem Reach.live (h : Reach E U x y) : U y := by cases h <;> assumption

theorem component_conn (E : Graph V) (U A : Region V) (x : V) :
    Connected E U (Reach E (rest U A) x) := by
  intro D a b _ pa _ pb da db
  have half : ∀ (P : Region V), P x → ∀ z, Reach E (rest U A) x z → ¬ P z →
      ∃ i j, Cut E U P i j ∧ Reach E (rest U A) x i ∧ Reach E (rest U A) x j := by
    intro P px z rz nz
    induction rz with
    | base => exact (nz px).elim
    | @step p q rp uq pq ih =>
      by_cases pp : P p
      · exact ⟨p,q,⟨rp.live.1,uq.1,pp,nz,pq⟩,rp,.step rp uq pq⟩
      · exact ih pp
  by_cases dx : D x
  · exact half D dx b pb db
  · obtain ⟨i,j,⟨ui,uj,di,dj,ij⟩,ri,rj⟩ := half (fun v => ¬ D v) dx a pa (fun na => na da)
    exact ⟨j,i,⟨uj,ui,Classical.byContradiction dj,di,E.symm ij⟩,rj,ri⟩

theorem connected_in_component (conn : Connected E U B) (dis : Away A B)
    (rx : Reach E (rest U A) x y) (by' : B y) : Sub (both U B) (Reach E (rest U A) x) := by
  intro v bv
  apply Classical.byContradiction
  intro no
  obtain ⟨i,j,⟨_,uj,ri,rj,ij⟩,_,bj⟩ :=
    conn (Reach E (rest U A) x) y v rx.live.1 by' bv.1 bv.2 rx no
  exact rj (.step ri ⟨uj,fun aj => dis aj bj⟩ ij)

/-- A component attached to a connected set in a forest has a unique
edge back to that set. -/
theorem component_exit (tree : Forest E U) (conn : Connected E U A)
    (ux : U x) (uy : U y) (ax : ¬ A x) (ay : A y) (xy : E.edge x y) :
    Exit E U (Reach E (rest U A) x) x y := by
  have rx : Reach E (rest U A) x x := .base ⟨ux,ax⟩
  refine ⟨⟨ux,uy,rx,fun ry => ry.live.2 ay,xy⟩,?_⟩
  rintro i j ⟨ui,uj,ri,rj,ij⟩
  have aj : A j := Classical.byContradiction (fun nj => rj (.step ri ⟨uj,nj⟩ ij))
  exact tree _ A (fun _ rp ap => rp.live.2 ap) (component_conn E U A x) conn
    x y i j ux uy ui uj rx ay ri aj xy ij

/-- Among the available pruning blocks containing x, take one of
maximum live size. No disjointness of the original cover is assumed. -/
theorem maximal_member (vs : List V) (all : ∀ v, v ∈ vs) (has : ∃ D, T.rule D ∧ D x ∧ Sub (both U D) S) :
    ∃ D, T.rule D ∧ D x ∧ Sub (both U D) S ∧
      ∀ B, T.rule B → Sub (both U B) S → Sub D B → Sub (both U B) D := by
  have bound : ∀ P, number vs P ≤ vs.length := fun P => List.length_filter_le _ _
  suffices aux : ∀ k D, T.rule D → D x → Sub (both U D) S →
      vs.length - number vs (both U D) ≤ k →
      ∃ D, T.rule D ∧ D x ∧ Sub (both U D) S ∧
        ∀ B, T.rule B → Sub (both U B) S → Sub D B → Sub (both U B) D by
    obtain ⟨D,r,d,s⟩ := has
    exact aux _ D r d s (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro D d dx sub size
    by_cases larger : ∃ B, T.rule B ∧ Sub (both U B) S ∧ Sub D B ∧
        ∃ v, U v ∧ B v ∧ ¬ D v
    · obtain ⟨B,b,s,db,v,uv,bv,dv⟩ := larger
      have lt : number vs (both U D) < number vs (both U B) :=
        number_strict vs (fun _ t => ⟨t.1,db t.2⟩) (all v) ⟨uv,bv⟩ (fun t => dv t.2)
      have := bound (both U B)
      exact ih _ (show vs.length - number vs (both U B) < k by omega) B b (db dx) s
        (Nat.le_refl _)
    · refine ⟨D,d,dx,sub,?_⟩
      intro B b s db v p
      exact Classical.byContradiction fun n => larger ⟨B,b,s,db,v,p.1,p.2,n⟩

def CoveredInside (T : Hierarchy V) (U S : Region V) :=
  ∀ x, U x → S x → ∃ D, T.rule D ∧ D x ∧ Sub (both U D) S

/-- Appendix B.1, the last branch cannot get stuck. Walk away from the
entrance until there is a deletable member of the cover. Each descent
strictly decreases the number of live vertices under consideration. -/
theorem covered_leaf (vs : List V) (all : ∀ v, v ∈ vs)
    (tree : Forest E U) (whole : Connected E U full)
    (blocks : ∀ ⦃D⦄, T.rule D → Connected E U D)
    (pendant : Leaf E U S) (cover : CoveredInside T U S) :
    ∃ D, T.rule D ∧ Leaf E U D := by
  suffices aux : ∀ n, ∀ A, number vs (both U A) ≤ n → Leaf E U A →
      CoveredInside T U A → ∃ D, T.rule D ∧ Leaf E U D from
    aux _ S (Nat.le_refl _) pendant cover
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro A bound ⟨i,j,exit⟩ h
    obtain ⟨ui,uj,ai,aj,ij⟩ := exit.1
    obtain ⟨D,d,di,sub,maximal⟩ := maximal_member vs all (h i ui ai)
    by_cases more : ∃ v, U v ∧ A v ∧ ¬ D v
    · obtain ⟨v,uv,av,dv⟩ := more
      obtain ⟨p,q,⟨up,uq,dp,dq,pq⟩,_,aq⟩ := exit.connected whole D i v ui ai uv av di dv
      let C := Reach E (rest U D) q
      have toA : Sub C A := by
        intro z hz
        induction hz with
        | base => exact aq
        | @step f g rf ug fg inner =>
          apply Classical.byContradiction
          intro ng
          have eq := (exit.2 f g ⟨rf.live.1,ug.1,inner,ng,fg⟩).1
          exact rf.live.2 (eq.symm ▸ di)
      have lt : number vs (both U C) < number vs (both U A) :=
        number_strict vs (fun _ t => ⟨t.1,toA t.2⟩) (all i) ⟨ui,ai⟩ (fun t => t.2.live.2 di)
      refine ih _ (Nat.lt_of_lt_of_le lt bound) C (Nat.le_refl _)
        ⟨q,p,component_exit tree (blocks d) uq up dq dp (E.symm pq)⟩ ?_
      intro z uz cz
      obtain ⟨B,b,bz,sb⟩ := h z uz (toA cz)
      have dis : Away D B := by
        rcases T.nested (T.member d) (T.member b) with db | bd | sep
        · exact (cz.live.2 (maximal B b sb db ⟨uz,bz⟩)).elim
        · exact (cz.live.2 (bd bz)).elim
        · exact sep
      exact ⟨B,b,bz,connected_in_component (blocks b) dis cz bz⟩
    · refine ⟨D,d,i,j,⟨ui,uj,di,fun dj => aj (sub ⟨uj,dj⟩),ij⟩,?_⟩
      rintro p q ⟨up,uq,dp,dq,pq⟩
      exact exit.2 p q ⟨up,uq,sub ⟨up,dp⟩,fun aq => more ⟨q,uq,aq,dq⟩,pq⟩

end Orienteering.Prune
