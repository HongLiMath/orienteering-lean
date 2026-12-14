import Orienteering.Peel

namespace Orienteering.Prune
variable {V : Type} {T : Hierarchy V} {E : Graph V} {U S A B F W J : Region V} {r x : V}

/-- A complete pruning sequence may use different blocks at successive
leaves. The block in the second invariant is the one currently being cut. -/
structure AtLeaf (T : Hierarchy V) (E : Graph V) (start F S : Region V) (v : V)
    : Prop extends Good T E start S F v where
  rule : T.rule S
  allMarks : ∀ ⦃D⦄, T.rule D → Leaf E F D → D v

def Next (T : Hierarchy V) (E : Graph V) (U F : Region V) (v : V) :=
  ∃ S, AtLeaf T E U F S v

/-- None of the rules is allowed to delete r. -/
def Safe (T : Hierarchy V) (r : V) := ∀ ⦃D⦄, T.rule D → ¬ D r
def Stable (T : Hierarchy V) (E : Graph V) (U : Region V) :=
  ∀ ⦃D⦄, T.rule D → Leaf E U D → False

structure Live (T : Hierarchy V) (E : Graph V) (U : Region V) : Prop where
  tree : Forest E U
  whole : Connected E U full
  rules : ∀ {D B}, T.rule D → T.block B → Sub B D → Connected E U B
  chain : SingleChain T E U full

theorem Live.ready (h : Live T E U) (a : T.rule A) (la : Leaf E U A) :
    Ready T E U A :=
  ⟨T.member a,h.tree,h.whole,h.rules a,
    fun _ _ ra rb _ _ => h.chain ra rb (fun _ _ => trivial) (fun _ _ => trivial),la⟩

theorem Live.part (h : Live T E U) (root : U r) (safe : Safe T r)
    (a : T.rule A) (la : Leaf E U A) : Part T E U full A :=
  ⟨T.member a,fun _ _ => trivial,la,⟨r,root,trivial,safe a⟩,
    fun b _ sep eb => h.chain a b (fun _ _ => trivial) (fun _ _ => trivial) la eb sep,.inl a⟩

theorem Live.remove (h : Live T E U) (root : U r) (safe : Safe T r)
    (a : T.rule A) (la : Leaf E U A) : Live T E (rest U A) := by
  have k := h.part root safe a la
  obtain ⟨i,j,ij⟩ := la
  have connect : ∀ {D}, T.rule D → Sub D full → Connected E U D :=
    fun hd _ => h.rules hd (T.member hd) (fun _ t => t)
  refine ⟨h.tree.restrict (fun _ v => v.1),h.whole.remove ij,
    fun d b sub => (h.rules d b sub).remove ij,?_⟩
  intro P Q p q pf qf ep eq sep
  exact sep (k.mark connect ij p pf ep) (k.mark connect ij q qf eq)

theorem Live.peelFixed (vs : List V) (all : ∀ v, v ∈ vs)
    (h : Live T E U) (root : U r) (safe : Safe T r)
    (a : T.rule A) (la : Leaf E U A) : Steps (fun F v => AtLeaf T E U F A v) U (rest U A) := by
  have k := h.part root safe a la
  apply promote (peel vs all (h.ready a la)) (fun _ t => t) h.whole
  intro F v up keep conn step
  exact ⟨step,a,fun _ d e => (k.during up keep conn step).mark d (fun _ _ => trivial) e⟩

theorem Next.lift_start {v : V} (step : Next T E (rest U A) F v)
    (a : T.rule A) (sub : Sub F (rest U A)) : Next T E U F v := by
  obtain ⟨D,d⟩ := step
  refine ⟨D,⟨⟨d.live,d.inside,d.leaf,d.mark,?_⟩,d.rule,d.allMarks⟩⟩
  intro w uw fw
  by_cases aw : A w
  · exact .inl ⟨A,a,aw,fun _ av fv => (sub fv).2 av⟩
  · exact d.chain ⟨uw,aw⟩ fw

theorem Steps.weaken {P Q : Region V → V → Prop} (h : Steps P F J)
    (sub : Sub F U) (change : ∀ {W v}, Sub W U → Sub J W → P W v → Q W v) :
    Steps Q F J := by
  induction h with
  | stop => exact .stop _
  | @del F Z v live step tail ih =>
    exact .del live (change sub (Steps.sub (.del live step tail)) step)
      (ih (fun _ f => sub f.1) change)

/-- A trace of complete block deletions, independent of the requested reward. -/
inductive Blocks (T : Hierarchy V) (E : Graph V) : Region V → Region V → Prop where
  | stop (U) : Blocks T E U U
  | cut {U A J} : T.rule A → Leaf E U A → Blocks T E (rest U A) J → Blocks T E U J

theorem Blocks.sub (h : Blocks T E U J) : Sub J U := by
  induction h with
  | stop => exact fun _ t => t
  | cut _ _ _ ih => exact fun _ z => (ih z).1

theorem Blocks.connected (h : Blocks T E U J) (conn : Connected E U S) : Connected E J S := by
  induction h with
  | stop => exact conn
  | cut _ la _ ih =>
    obtain ⟨p,q,pq⟩ := la
    exact ih (conn.remove pq)

theorem Blocks.root (h : Blocks T E U J) (safe : Safe T r) (ur : U r) : J r := by
  induction h with
  | stop => exact ur
  | cut a _ _ ih => exact ih ⟨ur,safe a⟩

theorem Blocks.cover (h : Blocks T E U J) (ux : U x) (jx : ¬ J x) : Covered T J x := by
  induction h with
  | stop => exact (jx ux).elim
  | @cut U A J a la tail ih =>
    by_cases ax : A x
    · exact ⟨A,a,ax,fun _ az jz => (tail.sub jz).2 az⟩
    · exact ih ⟨ux,ax⟩ jx

theorem Blocks.refine (vs : List V) (all : ∀ v, v ∈ vs)
    (h : Blocks T E U J) (live : Live T E U) (root : U r) (safe : Safe T r) :
    Steps (Next T E U) U J := by
  induction h with
  | stop => exact .stop _
  | @cut U A J a la tail ih =>
    have first : Steps (Next T E U) U (rest U A) := (live.peelFixed vs all root safe a la).weaken
      (fun _ t => t) (fun _ _ p => ⟨_,p⟩)
    have restSteps := ih (live.remove root safe a la) ⟨root,safe a⟩
    exact first.thenDo (restSteps.weaken (fun _ t => t) (fun up _ e => e.lift_start a up))

theorem prune (vs : List V) (all : ∀ v, v ∈ vs) (T : Hierarchy V) (E : Graph V)
    (U : Region V) : ∃ J, Blocks T E U J ∧ Stable T E J := by
  suffices aux : ∀ n, ∀ W, number vs W ≤ n → ∃ J, Blocks T E W J ∧ Stable T E J from
    aux _ U (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W bound
    by_cases has : ∃ D, T.rule D ∧ Leaf E W D
    · obtain ⟨D,d,⟨i,j,ij⟩⟩ := has
      have lt : number vs (rest W D) < number vs W :=
        number_strict vs (fun _ p => p.1) (all i) ij.1.1 (fun h => h.2 ij.1.2.2.1)
      obtain ⟨J,trace,stable⟩ := ih _ (Nat.lt_of_lt_of_le lt bound) _ (Nat.le_refl _)
      exact ⟨J,.cut d ⟨i,j,ij⟩ trace,stable⟩
    · exact ⟨W,.stop _,fun D d l => has ⟨D,d,l⟩⟩

/-- An irreducible connected rooted subgraph cannot be touched by pruning,
even if the ambient graph has additional edges or vertices. -/
theorem preserve {D : Graph V} (inc : Sub J U) (root : J r)
    (safe : Safe T r) (conn : Connected D J full) (stable : Stable T D J)
    (edges : ∀ ⦃i j⦄, J i → J j → D.edge i j → E.edge i j)
    (a : T.rule A) (la : Leaf E U A) : Away A J := by
  intro v av jv
  obtain ⟨x,y,he⟩ := la
  obtain ⟨i,j,ij,_,_⟩ := conn A v r jv trivial root trivial av (safe a)
  have embed : ∀ {p q}, Cut D J A p q → Cut E U A p q := by
    rintro p q ⟨jp,jq,ap,aq,pq⟩
    exact ⟨inc jp,inc jq,ap,aq,edges jp jq pq⟩
  obtain ⟨rfl,rfl⟩ := he.2 i j (embed ij)
  exact stable a ⟨i,j,ij,fun _ _ h => he.2 _ _ (embed h)⟩

theorem Blocks.preserve {D : Graph V} (h : Blocks T E U F)
    (inc : Sub J U) (root : J r) (safe : Safe T r)
    (conn : Connected D J full) (stable : Stable T D J)
    (edges : ∀ ⦃i j⦄, J i → J j → D.edge i j → E.edge i j) : Sub J F := by
  induction h with
  | stop => exact inc
  | cut a la _ ih =>
    have dis := Prune.preserve inc root safe conn stable edges a la
    exact ih (fun _ jv => ⟨inc jv,fun av => dis av jv⟩)

theorem Blocks.unique (h : Blocks T E U F) (k : Blocks T E U J) (conn : Connected E U full)
    (root : U r) (safe : Safe T r) (sf : Stable T E F) (sj : Stable T E J) : F = J := by
  have fj := k.preserve h.sub (h.root safe root) safe (h.connected conn) sf (fun _ _ _ _ e => e)
  have jf := h.preserve k.sub (k.root safe root) safe (k.connected conn) sj (fun _ _ _ _ e => e)
  exact funext fun _ => propext ⟨fun t => fj t,fun t => jf t⟩

end Orienteering.Prune
