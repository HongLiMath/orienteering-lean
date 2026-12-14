import Orienteering.Component

namespace Orienteering.Prune
variable {V : Type} {E G : Graph V} {A B U J : Region V} {x y : V}

/-- A second graph formed by replacing the unique link across J.
Every edge internal to either side is kept. -/
def InsideEq (E G : Graph V) (U J : Region V) :=
  ∀ ⦃i j⦄, U i → U j → (J i ↔ J j) → (E.edge i j ↔ G.edge i j)

theorem InsideEq.rev (h : InsideEq E G U J) : InsideEq G E U J :=
  fun _ _ ui uj same => (h ui uj same).symm

theorem InsideEq.conn (h : InsideEq E G U J) (conn : Connected E U A)
    (side : ∀ ⦃i j⦄, U i → U j → A i → A j → (J i ↔ J j)) :
    Connected G U A := by
  intro D a b ua aa ub ab da db
  obtain ⟨i,j,⟨ui,uj,di,dj,ij⟩,ai,aj⟩ := conn D a b ua aa ub ab da db
  exact ⟨i,j,⟨ui,uj,di,dj,(h ui uj (side ui uj ai aj)).mp ij⟩,ai,aj⟩

/-- Use any coloring defining a nonempty cut. If neither side of J
contains a crossing, the unique new link must itself cross. -/
theorem relink_connected (he : Leaf E U J) (old : Connected E U full)
    (hg : Exit G U J x y) (same : InsideEq E G U J) : Connected G U full := by
  obtain ⟨i,j,entry⟩ := he
  obtain ⟨ux,uy,jx,jy,xy⟩ := hg.1
  have inner := same.conn (entry.connected old) (fun _ _ _ _ l r => iff_of_true l r)
  have outer := same.conn (entry.flip.connected old) (fun _ _ _ _ l r => iff_of_false l r)
  intro D a b ua _ ub _ da db
  apply Classical.byContradiction
  intro fail
  have agree : ∀ {S : Region V}, Connected G U S → ∀ {p q}, U p → S p → U q → S q →
      (D p ↔ D q) := by
    intro S c p q up sp uq sq
    constructor
    · intro dp
      exact Classical.byContradiction fun dq => by
        obtain ⟨l,r,h,_,_⟩ := c D p q up sp uq sq dp dq
        exact fail ⟨l,r,h,trivial,trivial⟩
    · intro dq
      exact Classical.byContradiction fun dp => by
        obtain ⟨l,r,h,_,_⟩ := c D q p uq sq up sp dq dp
        exact fail ⟨l,r,h,trivial,trivial⟩
  have link : D x ↔ D y := by
    constructor
    · exact fun dx => Classical.byContradiction fun dy =>
        fail ⟨x,y,⟨ux,uy,dx,dy,xy⟩,trivial,trivial⟩
    · exact fun dy => Classical.byContradiction fun dx =>
        fail ⟨y,x,⟨uy,ux,dy,dx,G.symm xy⟩,trivial,trivial⟩
  have fix : ∀ p, U p → (D p ↔ D y) := by
    intro p up
    by_cases jp : J p
    · exact (agree inner up jp ux jx).trans link
    · exact agree outer up jp uy jy
  exact db ((fix b ub).mpr ((fix a ua).mp da))

private theorem side_forest (tree : Forest E U)
    (same : InsideEq E G U J) : Forest G (rest U J) := by
  have sub : Sub (rest U J) U := fun _ t => t.1
  have cv : ∀ {S}, Connected G (rest U J) S → Connected E U (both (rest U J) S) :=
    fun h => same.rev.conn (h.restrict sub)
      (fun _ _ _ _ p q => iff_of_false p.1.2 q.1.2)
  intro P Q dis cp cq i j a b ui uj ua ub pi qj pa qb ij ab
  exact tree _ _ (fun _ p q => dis p.2 q.2) (cv cp) (cv cq)
    i j a b ui.1 uj.1 ua.1 ub.1 ⟨ui,pi⟩ ⟨uj,qj⟩ ⟨ua,pa⟩ ⟨ub,qb⟩
    ((same ui.1 uj.1 (iff_of_false ui.2 uj.2)).mpr ij)
    ((same ua.1 ub.1 (iff_of_false ua.2 ub.2)).mpr ab)

private theorem internal_pair (hg : Exit G U J x y)
    (ff : Forest G (rest U J)) (dis : Away A B)
    (ca : Connected G U A) (cb : Connected G U B)
    {i j a b : V} (ui : U i) (uj : U j) (ua : U a) (ub : U b)
    (ai : A i) (bj : B j) (aa : A a) (bb : B b) (ij : G.edge i j) (ab : G.edge a b)
    (ni : ¬ J i) (nj : ¬ J j) : a = i ∧ b = j := by
  have na : ¬ J a := by
    intro ja
    have ha := hg.hits ca ua aa ja ui ai ni
    by_cases jb : J b
    · exact dis ha.1 (hg.hits cb ub bb jb uj bj nj).1
    · exact dis ha.2 ((hg.2 a b ⟨ua,ub,ja,jb,ab⟩).2 ▸ bb)
  have nb : ¬ J b := by
    intro jb
    have hb := hg.hits cb ub bb jb uj bj nj
    exact dis ((hg.2 b a ⟨ub,ua,jb,na,G.symm ab⟩).2 ▸ aa) hb.2
  exact ff _ _ dis (ca.remove hg) (cb.remove hg) i j a b
    ⟨ui,ni⟩ ⟨uj,nj⟩ ⟨ua,na⟩ ⟨ub,nb⟩ ai bj aa bb ij ab

private theorem crossing_pair (hg : Exit G U J x y) (dis : Away A B)
    (ca : Connected G U A) (cb : Connected G U B)
    {i j a b : V} (ui : U i) (uj : U j) (ua : U a) (ub : U b)
    (ai : A i) (bj : B j) (aa : A a) (bb : B b) (ij : G.edge i j) (ab : G.edge a b)
    (ji : J i) (nj : ¬ J j) : a = i ∧ b = j := by
  obtain ⟨rfl,rfl⟩ := hg.2 i j ⟨ui,uj,ji,nj,ij⟩
  have ja : J a := Classical.byContradiction fun na =>
    dis (hg.hits ca ui ai ji ua aa na).2 bj
  have nb : ¬ J b := fun jb => dis ai (hg.hits cb ub bb jb uj bj nj).1
  exact hg.2 a b ⟨ua,ub,ja,nb,ab⟩

theorem relink_forest (tree : Forest E U) (hg : Exit G U J x y)
    (same : InsideEq E G U J) : Forest G U := by
  have same' : InsideEq E G U (outside J) := by
    intro i j ui uj eq
    apply same ui uj
    unfold outside at eq
    grind
  intro A B dis ca cb i j a b ui uj ua ub ai bj aa bb ij ab
  by_cases ji : J i <;> by_cases jj : J j
  · exact internal_pair hg.flip (side_forest tree same') dis ca cb
      ui uj ua ub ai bj aa bb ij ab (fun t => t ji) (fun t => t jj)
  · exact crossing_pair hg dis ca cb ui uj ua ub ai bj aa bb ij ab ji jj
  · exact crossing_pair hg.flip dis ca cb ui uj ua ub ai bj aa bb ij ab ji (fun t => t jj)
  · exact internal_pair hg (side_forest tree same) dis ca cb ui uj ua ub ai bj aa bb ij ab ji jj

/-- Cut the old link and reconnect at x in J and y outside J. -/
def relink (E : Graph V) (J : Region V) (x y : V) : Graph V where
  edge i j := ((J i ↔ J j) ∧ E.edge i j) ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  symm := by
    rintro i j (⟨eq,h⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .inl ⟨eq.symm,E.symm h⟩
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)

theorem relink_exit (E : Graph V) (ux : U x) (uy : U y) (jx : J x) (jy : ¬ J y) :
    Exit (relink E J x y) U J x y := by
  refine ⟨⟨ux,uy,jx,jy,.inr (.inl ⟨rfl,rfl⟩)⟩,?_⟩
  rintro i j ⟨_,_,ji,jj,ij⟩
  change ((_ ↔ _) ∧ E.edge i j) ∨ _ ∨ _ at ij
  rcases ij with ⟨eq,_⟩ | t | ⟨rfl,rfl⟩
  · exact (jj (eq.mp ji)).elim
  · exact t
  · exact (jy ji).elim

theorem relink_inside (E : Graph V) (U : Region V) (jx : J x) (jy : ¬ J y) :
    InsideEq E (relink E J x y) U J := by
  intro i j _ _ eq
  refine ⟨fun h => .inl ⟨eq,h⟩,?_⟩
  rintro (⟨_,h⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact h
  · exact (jy (eq.mp jx)).elim
  · exact (jy (eq.mpr jx)).elim

end Orienteering.Prune
