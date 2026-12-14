import Orienteering.Cuts

namespace Orienteering.Prune
variable {V : Type} {U S A B : Region V} {T : Hierarchy V} {E : Graph V}

def Spans (T : Hierarchy V) (U S A : Region V) :=
  ∀ ⦃D p q⦄, T.block D → U p → A p → D p → U q → S q → ¬ A q → D q →
    Sub (both U S) D

/-- Descend past empty children. Once both sides are occupied, a
hierarchy block meeting both must contain every live vertex of S. -/
theorem exposed_child (hs : Binary T.block S) {x z : V}
    (_ux : U x) (sx : S x) (uz : U z) (sz : S z) (ne : z ≠ x) :
    ∃ A B, T.block A ∧ T.block B ∧ Sub A S ∧ Sub B S ∧ Away A B ∧
      B x ∧ (∃ v, U v ∧ A v) ∧ (∀ v, U v → S v → ¬ A v → B v) := by
  induction hs generalizing z with
  | tip single => exact (ne (single z x sz sx)).elim
  | @fork S A B ha hb dis cover _ _ left right =>
    have a : Sub A S := fun v h => (cover v).mpr (.inl h)
    have b : Sub B S := fun v h => (cover v).mpr (.inr h)
    rcases (cover x).mp sx with ax | bx
    · by_cases has : ∃ v, U v ∧ B v
      · exact ⟨B,A,hb,ha,b,a,dis.flip,ax,has,fun v _ sv nb => ((cover v).mp sv).resolve_right nb⟩
      · have only : ∀ v, U v → S v → A v := fun v uv sv =>
          ((cover v).mp sv).resolve_right (fun bv => has ⟨v,uv,bv⟩)
        obtain ⟨C,D,hc,hd,c,d,cd,dx,live,other⟩ := left ax uz (only z uz sz) ne
        exact ⟨C,D,hc,hd,c.trans a,d.trans a,cd,dx,live,fun v uv sv => other v uv (only v uv sv)⟩
    · by_cases has : ∃ v, U v ∧ A v
      · exact ⟨A,B,ha,hb,a,b,dis,bx,has,fun v _ sv na => ((cover v).mp sv).resolve_left na⟩
      · have only : ∀ v, U v → S v → B v := fun v uv sv =>
          ((cover v).mp sv).resolve_left (fun av => has ⟨v,uv,av⟩)
        obtain ⟨C,D,hc,hd,c,d,cd,dx,live,other⟩ := right bx uz (only z uz sz) ne
        exact ⟨C,D,hc,hd,c.trans b,d.trans b,cd,dx,live,fun v uv sv => other v uv (only v uv sv)⟩

theorem far_child (h : Ready T E U S) {x y z : V} (he : Exit E U S x y)
    (uz : U z) (sz : S z) (ne : z ≠ x) :
    ∃ A, T.block A ∧ Sub A S ∧ Leaf E U A ∧ ¬ A x ∧ Spans T U S A := by
  obtain ⟨ux,_,sx,_,_⟩ := he.1
  obtain ⟨A,B,ha,hb,a,b,dis,bx,⟨v,uv,av⟩,other⟩ :=
    exposed_child (T.refine h.block) ux sx uz sz ne
  have ax : ¬ A x := fun ax => dis ax bx
  obtain ⟨p,q,cut,_,sq⟩ :=
    h.localConn h.block (fun _ t => t) A v x uv (a av) ux sx av ax
  have near : ∀ {i j}, Cut E U A i j → B j := by
    rintro i j ⟨ui,uj,ai,aj,ij⟩
    apply other j uj _ aj
    exact Classical.byContradiction fun nj =>
      ax ((he.2 i j ⟨ui,uj,a ai,nj,ij⟩).1 ▸ ai)
  refine ⟨A,ha,a,⟨p,q,cut,?_⟩,ax,?_⟩
  · intro i j ij
    exact h.tree A B dis (h.localConn ha a) (h.localConn hb b) p q i j
      cut.1 cut.2.1 ij.1 ij.2.1 cut.2.2.1 (near cut) ij.2.2.1 (near ij)
      cut.2.2.2.2 ij.2.2.2.2
  · intro D i j hd ui ai di uj sj aj dj
    have bj := other j uj sj aj
    have ad : Sub A D := by
      rcases T.nested ha hd with sub | sub | sep
      · exact sub
      · exact (aj (sub dj)).elim
      · exact (sep ai di).elim
    have bd : Sub B D := by
      rcases T.nested hb hd with sub | sub | sep
      · exact sub
      · exact (dis ai (sub di)).elim
      · exact (sep bj dj).elim
    intro w hw
    by_cases aw : A w
    · exact ad aw
    · exact bd (other w hw.1 hw.2 aw)

structure Part (T : Hierarchy V) (E : Graph V) (U S A : Region V) : Prop where
  block : T.block A
  inside : Sub A S
  exit : Leaf E U A
  proper : ∃ v, U v ∧ S v ∧ ¬ A v
  noOther : ∀ {B}, T.rule B → Sub B S → Away A B → Leaf E U B → False
  payment : T.rule A ∨ Spans T U S A

theorem pick_part (h : Ready T E U S) (many : ∃ u v, U u ∧ S u ∧ U v ∧ S v ∧ v ≠ u) :
    ∃ A, Part T E U S A := by
  by_cases found : ∃ D, T.rule D ∧ Sub D S ∧ Leaf E U D ∧ ∃ v, U v ∧ S v ∧ ¬ D v
  · obtain ⟨D,r,d,e,live⟩ := found
    exact ⟨D,T.member r,d,e,live,fun rb b sep eb => h.chain r rb d b e eb sep,.inl r⟩
  · obtain ⟨x,y,he⟩ := h.exit
    obtain ⟨u,v,uu,su,uv,sv,ne⟩ := many
    have two : ∃ z, U z ∧ S z ∧ z ≠ x := by
      by_cases eq : u = x
      · exact ⟨v,uv,sv,eq ▸ ne⟩
      · exact ⟨u,uu,su,eq⟩
    obtain ⟨z,uz,sz,zx⟩ := two
    obtain ⟨D,d,sub,e,dx,spans⟩ := far_child h he uz sz zx
    refine ⟨D,d,sub,e,⟨x,he.1.1,he.1.2.2.1,dx⟩,?_,.inr spans⟩
    intro B rb b sep eb
    obtain ⟨p,q,pq⟩ := e
    exact found ⟨B,rb,b,eb,p,pq.1.1,sub pq.1.2.2.1,sep pq.1.2.2.1⟩

theorem Part.subready (k : Part T E U S A) (h : Ready T E U S) : Ready T E U A :=
  ⟨k.block,h.tree,h.whole,fun b s => h.localConn b (s.trans k.inside),
   fun _ _ ra rb a b => h.chain ra rb (a.trans k.inside) (b.trans k.inside),k.exit⟩

/-- On removing a whole part, every rule which can now be pruned
contains the surviving endpoint y, even when the part was not a rule. -/
theorem Part.mark (k : Part T E U S A)
    (conn : ∀ {D}, T.rule D → Sub D S → Connected E U D)
    {x y : V} (he : Exit E U A x y)
    (rb : T.rule B) (b : Sub B S) (eb : Leaf E (rest U A) B) : B y := by
  obtain ⟨p,q,pq⟩ := eb
  have up := pq.1.1.1
  have bp := pq.1.2.2.1
  have ap := pq.1.1.2
  rcases T.nested k.block (T.member rb) with ab | ba | sep
  · exact (he.hits (conn rb b) he.1.1 (ab he.1.2.2.1)
      he.1.2.2.1 up bp ap).2
  · exact (ap (ba bp)).elim
  · exact Classical.byContradiction fun no =>
      k.noOther rb b sep (he.lift sep (fun _ h => h.1) (fun _ h => h) (.inr no) ⟨p,q,pq⟩)

theorem Part.remaining (k : Part T E U S A) (h : Ready T E U S) :
    Ready T E (rest U A) S := by
  obtain ⟨x,y,he⟩ := k.exit
  refine ⟨h.block,h.tree.restrict (fun _ hu => hu.1),h.whole.remove he,
    fun r s => (h.localConn r s).remove he,?_,?_⟩
  · intro B C rb rc b c eb ec sep
    exact sep (k.mark (fun r d => h.localConn (T.member r) d) he rb b eb) (k.mark (fun r d => h.localConn (T.member r) d) he rc c ec)
  · obtain ⟨i,j,ij⟩ := h.exit
    obtain ⟨p,up,sp,ap⟩ := k.proper
    have ai : ¬ A i := by
      intro ai
      have sy := (he.hits (h.localConn h.block (fun _ t => t)) ij.1.1 ij.1.2.2.1 ai up sp ap).2
      have aj : ¬ A j := fun t => ij.1.2.2.2.1 (k.inside t)
      have eq := (he.2 i j ⟨ij.1.1,ij.1.2.1,ai,aj,ij.1.2.2.2.2⟩).2
      exact ij.1.2.2.2.1 (eq.symm ▸ sy)
    have aj : ¬ A j := fun t => ij.1.2.2.2.1 (k.inside t)
    exact ⟨i,j,⟨⟨ij.1.1,ai⟩,⟨ij.1.2.1,aj⟩,ij.1.2.2⟩,
      fun m n mn => ij.2 m n ⟨mn.1.1,mn.2.1.1,mn.2.2⟩⟩

end Orienteering.Prune
