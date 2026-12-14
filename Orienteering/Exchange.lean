import Orienteering.Track

namespace Orienteering.Prune
variable {V : Type} {T : Hierarchy V} {E G : Graph V}
    {U S A B F J K : Region V} {r x y : V}

theorem Steps.induced (h : Steps (Next T E U) F J)
    (whole : Connected E F full) : Connected E J full := by
  induction h with
  | stop => exact whole
  | del _ step _ ih =>
    obtain ⟨_,d⟩ := step
    obtain ⟨_,_,exit⟩ := d.leaf
    exact ih (whole.remove exit)

/-- The temporarily protected endpoint y lies on the path to every
live vertex outside J. A rule containing y but not v would therefore
have two distinct crossing edges. -/
theorem through_anchor (conn : Connected G J full) (whole : Connected G F full)
    (sub : Sub F U) (keep : Sub J F) (cut : Exit G U J y x)
    (root : J r) (br : ¬ B r) (by' : B y) (leaf : Leaf G F B)
    {v : V} (fv : F v) (nv : ¬ J v) : B v := by
  have jy := cut.1.2.2.1
  have fx := cut.flip.alive sub whole fv nv (keep jy)
  have cf : Exit G F J y x :=
    ⟨⟨keep jy,fx,cut.1.2.2⟩,fun _ _ e => cut.2 _ _ ⟨sub e.1,sub e.2.1,e.2.2⟩⟩
  obtain ⟨i,j,h⟩ := leaf
  obtain ⟨p,q,c,jp,jq⟩ := conn B y r jy trivial root trivial by' br
  have qj := (h.2 p q ⟨keep c.1,keep c.2.1,c.2.2⟩).2
  have jj : J j := qj ▸ c.2.1
  have bx : B x := by
    apply Classical.byContradiction
    intro nx
    have xj := (h.2 y x ⟨keep jy,fx,by',nx,cf.1.2.2.2.2⟩).2
    exact cf.1.2.2.2.1 (xj.symm ▸ jj)
  apply Classical.byContradiction
  intro nb
  exact (h.hits (cf.flip.connected whole) fx cf.1.2.2.2.1 bx fv nv nb).2 jj

theorem Steps.weaken_conn {P Q : Region V → V → Prop}
    (h : Steps P F J) (sub : Sub F U) (whole : Connected G F full)
    (change : ∀ {W v}, Sub W U → Sub J W → Connected G W full → P W v →
        Q W v ∧ Leaf G W (one v)) : Steps Q F J := by
  induction h with
  | stop => exact .stop _
  | del live step tail ih =>
    obtain ⟨new,⟨_,_,exit⟩⟩ := change sub (Steps.sub (.del live step tail)) whole step
    exact .del live new (ih (fun _ t => sub t.1) (whole.remove exit) change)

theorem phase_marks {p q : V} (ref : Exit E U J p q) (same : InsideEq E G U J)
    (safe : Safe T r) (root : J r)
    (conn : Connected G J full) (base : Stable (protect T y) G J)
    (cut : Exit G U J y x) (path : Steps (Tracks (off T J) G U q) F J)
    (sub : Sub F U) (whole : Connected G F full) : Steps (Positioned T E G U J) F J := by
  apply path.weaken_conn sub whole
  intro W v up keep c step
  obtain ⟨D,d,hits⟩ := step
  have nv : ¬ J v := d.rule.2 d.inside
  refine ⟨?_,d.leaf⟩
  have mark : ∀ ⦃B⦄, T.rule B → Leaf G W B → B v := by
    intro B b e
    by_cases by' : B y
    · exact through_anchor conn c up keep cut root (safe b) by' e d.live nv
    · have sep := preserve keep root (T := protect T y) (fun _ t => safe t.1) conn base
        (fun _ _ _ _ z => z) (A := B) ⟨b,by'⟩ e
      exact d.allMarks ⟨b,sep⟩ e
  refine ⟨D,⟨⟨d.live,d.inside,d.leaf,fun _ b _ => mark b,?_⟩,d.rule.1,mark⟩,spans_of_track ref same up d.rule hits⟩
  intro w uw nw
  rcases d.chain uw nw with ⟨Q,q,qw,sep⟩ | k
  · exact .inl ⟨Q,q.1,qw,sep⟩
  · exact .inr k

theorem after_phase (same : InsideEq E G U J) (ju : Sub J U)
    (cover : ∀ v, U v → ¬ J v → Covered T J v)
    (path : Steps (Next T E J) J K) : Steps (Positioned T E G U J) J K := by
  apply path.weaken (fun _ t => t)
  intro W v wj _ step
  obtain ⟨D,d⟩ := step
  have eq : ∀ ⦃i j⦄, W i → W j → (E.edge i j ↔ G.edge i j) :=
    fun _ _ wi wj' => same (ju (wj wi)) (ju (wj wj')) (iff_of_true (wj wi) (wj wj'))
  have mark : ∀ ⦃B⦄, T.rule B → Leaf G W B → B v :=
    fun _ b e => d.allMarks b (e.transfer (fun _ _ ui uj _ _ => (eq ui uj).symm))
  refine ⟨D,⟨⟨d.live,d.inside,d.leaf.transfer (fun _ _ ui uj _ _ => eq ui uj),
    fun _ b _ => mark b,?_⟩,d.rule,mark⟩,?_⟩
  · intro z uz wz
    by_cases jz : J z
    · exact d.chain jz wz
    · obtain ⟨B,b,bz,sep⟩ := cover _ uz jz
      exact .inl ⟨B,b,bz,fun _ b' w => sep b' (wj w)⟩
  · rintro B _ _ _ ⟨z,wz,_,nz⟩
    exact (nz (wj wz)).elim

theorem Blocks.extend {P : Region V → Prop} (h : Blocks (select T P) E U J)
    (k : Blocks T E J K) : Blocks T E U K := by
  induction h with
  | stop => exact k
  | cut a l _ ih => exact .cut a.1 l (ih k)

/-- All hierarchy blocks inside a rule are connected in the reference tree. -/
def Compatible (T : Hierarchy V) (E : Graph V) (U : Region V) :=
  ∀ ⦃D B⦄, T.rule D → T.block B → Sub B D → Connected E U B

/-- Every edge of the selected tree is in the one-edge augmentation
and the removed reference edge is the only old edge across the cut. -/
def Rotated (T : Hierarchy V) (E G : Graph V) (U K : Region V) (x y : V) :=
  (∀ ⦃i j⦄, U i → U j → G.edge i j → (plus E x y).edge i j) ∧
  ∃ J, Leaf E U J ∧ InsideEq E G U J ∧ (Exit G U J y x ∨ Exit G U J x y) ∧
    Steps (Positioned T E G U J) U K

private theorem exchange_dir (vs : List V) (all : ∀ v, v ∈ vs)
    (safe : Safe T r) (root : U r)
    (tree : Forest E U) (conn : Connected E U full) (blocks : Compatible T E U)
    (ux : U x) (uy : U y) (stable : Stable T (plus E x y) U)
    (exposed : ∃ D, (protect T y).rule D ∧ Leaf E U D)
    (run : Blocks T E U K) (last : Stable T E K) :
    ∃ G, Rotated T E G U K x y ∧ Forest G U ∧ Connected G U full := by
  have sy : Safe (protect T y) y := fun _ d => d.2
  have mark := plus_mark stable
  have live : Live (protect T y) E U :=
    ⟨tree,conn,fun d b s => blocks d.1 b s,mark.chain⟩
  obtain ⟨J,pre,core⟩ := prune vs all (protect T y) E U
  have jy := pre.root sy uy
  have jr := pre.root (r := r) (fun _ d => safe d.1) root
  have ju := pre.sub
  obtain ⟨nx,⟨p,q,old⟩⟩ : ¬ J x ∧ Leaf E U J := by
    rcases pre.branch live sy uy mark with eq | h
    · obtain ⟨D,d,e⟩ := exposed
      exact (core d (eq ▸ e)).elim
    · exact h
  let G := relink E J y x
  have cut : Exit G U J y x := relink_exit E uy ux jy nx
  have same : InsideEq E G U J := relink_inside E U jy nx
  have newTree := relink_forest tree cut same
  have newConn := relink_connected ⟨p,q,old⟩ conn cut same
  have newLive : Live (off T J) G U := by
    refine ⟨newTree,newConn,?_,(rotated_mark stable old).chain⟩
    intro D B d b s
    exact same.conn (blocks d.1 b s)
      (fun _ _ _ _ l r' => iff_of_false (d.2 (s l)) (d.2 (s r')))
  have cv : ∀ v, U v → ¬ J v → Covered T J v := by
    intro v uv nv
    obtain ⟨D,d,dv,sep⟩ := pre.cover uv nv
    exact ⟨D,d.1,dv,sep⟩
  obtain ⟨F,first,done⟩ := prune vs all (off T J) G U
  have eq := phase_end vs all newLive cut ju cv first done
  subst F
  have firstSteps := first.track vs all newLive root (fun _ d => safe d.1)
    old.1.2.1 (rotated_mark stable old)
  have cj := pre.connected conn
  have cg := first.connected newConn
  have sg : Stable (protect T y) G J := by
    intro D d e
    exact core d (e.transfer (fun _ _ ji jj _ _ =>
      (same (ju ji) (ju jj) (iff_of_true ji jj)).symm))
  have phase := phase_marks old same safe jr cg sg cut firstSteps (fun _ h => h) newConn
  have markJ : Marked T E J y := fun _ a l =>
    Classical.byContradiction (fun ny => core ⟨a,ny⟩ l)
  have liveJ : Live T E J :=
    ⟨tree.restrict ju,cj,fun d b s => pre.connected (blocks d b s),markJ.chain⟩
  obtain ⟨L,second,sl⟩ := prune vs all T E J
  have eq := run.unique (pre.extend second) conn root safe last sl
  subst L
  have phase' := after_phase same ju cv (second.refine vs all liveJ jr safe)
  refine ⟨G,⟨?_,J,⟨p,q,old⟩,same,.inl cut,phase.thenDo phase'⟩,newTree,newConn⟩
  rintro i j _ _ (⟨_,e⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact .inl e
  · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)

/-- The one-edge exchange in Appendix B.1. U is the vertex set left
after pruning the augmented graph, E is the reference tree on U.
The orientation of the edge is selected in the proof. -/
theorem exchange (vs : List V) (all : ∀ v, v ∈ vs)
    (safe : Safe T r) (root : U r)
    (tree : Forest E U) (conn : Connected E U full) (blocks : Compatible T E U)
    (ux : U x) (uy : U y) (stable : Stable T (plus E x y) U)
    (run : Blocks T E U K) (last : Stable T E K) (changed : U ≠ K) :
    ∃ G, Rotated T E G U K x y ∧ Forest G U ∧ Connected G U full := by
  have someRule : ∃ D, T.rule D ∧ Leaf E U D := by
    cases run with
    | stop => exact (changed rfl).elim
    | cut d e _ => exact ⟨_,d,e⟩
  obtain ⟨D,d,e⟩ := someRule
  rcases separating stable d e with nx | ny
  · rw [plus_comm] at stable
    obtain ⟨G,⟨sub,J,leaf,same,links,steps⟩,ft,ct⟩ :=
      exchange_dir vs all safe root tree conn blocks uy ux stable ⟨D,⟨d,nx⟩,e⟩ run last
    rw [plus_comm] at sub
    exact ⟨G,⟨sub,J,leaf,same,links.symm,steps⟩,ft,ct⟩
  · exact exchange_dir vs all safe root tree conn blocks ux uy stable ⟨D,⟨d,ny⟩,e⟩ run last

end Orienteering.Prune
