import Orienteering.Exchange

namespace Orienteering.Prune
variable {V : Type} {T : Hierarchy V} {E H : Graph V}
    {U M K L : Region V} {r x y : V}

theorem connected_more (h : Connected E U full)
    (extra : ∀ ⦃i j⦄, U i → U j → E.edge i j → H.edge i j) : Connected H U full := by
  intro D a b ua ha ub hb da db
  obtain ⟨i,j,⟨ui,uj,di,dj,ij⟩,_,_⟩ := h D a b ua ha ub hb da db
  exact ⟨i,j,⟨ui,uj,di,dj,extra ui uj ij⟩,trivial,trivial⟩

theorem Blocks.keep_link (trace : Blocks T (plus E x y) U M) (mx : M x) (my' : M y) :
    Blocks T E U M := by
  induction trace with
  | stop => exact .stop _
  | @cut W D Z rule leaf tail ih =>
    have dx := (tail.sub mx).2
    have dy := (tail.sub my').2
    refine .cut rule (leaf.transfer ?_) (ih mx my')
    intro i j _ _ di _
    refine ⟨?_,fun e => .inl e⟩
    rintro (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact h
    · exact (dx di).elim
    · exact (dy di).elim

/-- Every irreducible subgraph of either input tree survives in M. If M
has any extra vertex, both endpoints of the added edge must survive. -/
theorem link_survives (safe : Safe T r) (root : U r)
    (conn : Connected E U full)
    (small : Blocks T E U K) (ks : Stable T E K)
    (aug : Blocks T (plus E x y) U M) (ms : Stable T (plus E x y) M)
    (neq : M ≠ K) : M x ∧ M y := by
  apply Classical.byContradiction
  intro missing
  have same : ∀ ⦃i j⦄, M i → M j → (plus E x y).edge i j → E.edge i j := by
    rintro i j mi mj (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact h
    · exact (missing ⟨mi,mj⟩).elim
    · exact (missing ⟨mj,mi⟩).elim
  have km := aug.preserve small.sub (small.root safe root) safe (small.connected conn) ks
    (fun _ _ _ _ e => .inl e)
  have cm := aug.connected (connected_more conn (fun _ _ _ _ e => .inl e))
  have mk := small.preserve aug.sub (aug.root safe root) safe cm ms same
  exact neq (funext fun _ => propext ⟨fun t => mk t, fun t => km t⟩)

theorem compare_edges (vs : List V) (all : ∀ v, v ∈ vs)
    (safe : Safe T r) (root : U r)
    (tree : Forest E U) (conn : Connected E U full) (blocks : Compatible T E U)
    (other : Connected H U full)
    (diff : ∀ ⦃i j⦄, U i → U j → H.edge i j → (plus E x y).edge i j)
    (small : Blocks T E U K) (ks : Stable T E K)
    (large : Blocks T H U L) (ls : Stable T H L) (strict : ¬ Sub L K) :
    ∃ M G, Sub M U ∧ Sub L M ∧ Rotated T E G M K x y ∧
      Forest G M ∧ Connected G M full := by
  obtain ⟨M,aug,ms⟩ := prune vs all T (plus E x y) U
  have lm := aug.preserve large.sub (large.root safe root) safe (large.connected other) ls
    (fun _ _ li lj => diff (large.sub li) (large.sub lj))
  have neq : M ≠ K := fun eq => strict (eq ▸ lm)
  obtain ⟨mx,my'⟩ := link_survives safe root conn small ks aug ms neq
  have raw := aug.keep_link mx my'
  have cm := raw.connected conn
  have cblock : Compatible T E M :=
    fun _ _ d b s => raw.connected (blocks d b s)
  obtain ⟨J,path,js⟩ := prune vs all T E M
  have km := raw.preserve small.sub (small.root safe root) safe (small.connected conn) ks
    (fun _ _ _ _ e => e)
  have kj := path.preserve km (small.root safe root) safe (small.connected conn) ks
    (fun _ _ _ _ e => e)
  have jk := small.preserve (path.sub.trans raw.sub) (path.root safe (raw.root safe root))
    safe (path.connected cm) js (fun _ _ _ _ e => e)
  have eq : K = J := funext fun _ => propext ⟨fun t => kj t, fun t => jk t⟩
  subst J
  obtain ⟨G,rot,ft,ct⟩ := exchange vs all safe (raw.root safe root)
    (tree.restrict raw.sub) cm cblock mx my' ms path ks neq
  exact ⟨M,G,raw.sub,lm,rot,ft,ct⟩

/-- If a single rule is restored, only that rule can be eligible at
the first step. The marked deletion argument then applies directly. -/
theorem compare_rule (vs : List V) (all : ∀ v, v ∈ vs)
    (safe : Safe T r) (root : U r)
    (tree : Forest E U) (conn : Connected E U full) (blocks : Compatible T E U)
    (small : Blocks T E U K) (ks : Stable T E K) (D : Region V)
    (large : Blocks (select T (fun A => A ≠ D)) E U L)
    (ls : Stable (select T (fun A => A ≠ D)) E L) :
    Steps (Next T E L) L K := by
  have chain : SingleChain T E L full := by
    intro A B a b _ _ la lb sep
    have eqA : A = D := Classical.byContradiction fun t => ls ⟨a,t⟩ la
    have eqB : B = D := Classical.byContradiction fun t => ls ⟨b,t⟩ lb
    obtain ⟨v,_,e⟩ := la
    exact sep e.1.2.2.1 ((eqA.trans eqB.symm) ▸ e.1.2.2.1)
  have live : Live T E L :=
    ⟨tree.restrict large.sub,large.connected conn,
      fun d b s => large.connected (blocks d b s),chain⟩
  obtain ⟨J,trace,stable⟩ := prune vs all T E L
  have eq := small.unique (large.extend trace) conn root safe ks stable
  subst J
  exact trace.refine vs all live (large.root (r := r) (fun _ a => safe a.1) root) safe

/-- Record the vertices and the live sets at which they are removed. -/
inductive Trace (P : Region V → V → Prop) :
    Region V → Region V → List (Region V × V) → Prop where
  | stop (U) : Trace P U U []
  | del {U Z v xs} : U v → P U v → Trace P (rest U (one v)) Z xs →
      Trace P U Z ((U,v) :: xs)

theorem Steps.finite {P : Region V → V → Prop} (vs : List V) (all : ∀ v, v ∈ vs)
    (steps : Steps P M K) :
    ∃ xs, Trace P M K xs ∧ xs.length + number vs K ≤ number vs M := by
  induction steps with
  | stop => exact ⟨[],.stop _,by simp⟩
  | @del U Z v live step _ ih =>
    obtain ⟨xs,trace,h⟩ := ih
    have lt : number vs (rest U (one v)) < number vs U :=
      number_strict vs (fun _ t => t.1) (all v) live (fun z => z.2 rfl)
    exact ⟨_,.del live step trace,by simp only [List.length_cons]; omega⟩

end Orienteering.Prune
