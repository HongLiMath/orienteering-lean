import Orienteering.Relink

namespace Orienteering.Prune
variable {V : Type} {T : Hierarchy V} {E G : Graph V}
    {U S A B F J : Region V} {r x y : V}

def Marked (T : Hierarchy V) (E : Graph V) (U : Region V) (x : V) :=
  ∀ ⦃A⦄, T.rule A → Leaf E U A → A x

theorem Marked.chain (h : Marked T E U x) : SingleChain T E U full :=
  fun _ _ a b _ _ la lb sep => sep (h a la) (h b lb)

/-- All removed vertices form one branch. If another block is cut,
it contains the surviving endpoint of the previous cut. -/
theorem Blocks.branch (h : Blocks T E U J) (live : Live T E U)
    (safe : Safe T r) (root : U r) (mark : Marked T E U x) :
    U = J ∨ (¬ J x ∧ Leaf E U J) := by
  induction h generalizing x with
  | stop => exact .inl rfl
  | @cut W D Z rule leaf tail ih =>
    have part := live.part root safe rule leaf
    obtain ⟨p,q,cut⟩ := leaf
    have next : Marked T E (rest W D) q :=
      fun _ b e => part.mark (fun d _ => live.rules d (T.member d) (fun _ t => t))
        cut b (fun _ _ => trivial) e
    refine .inr ⟨fun zx => (tail.sub zx).2 (mark rule ⟨p,q,cut⟩),?_⟩
    rcases ih (live.remove root safe rule ⟨p,q,cut⟩) ⟨root,safe rule⟩ next with eq | ⟨nq,i,j,he⟩
    · rw [← eq]
      have cq := cut.1
      refine ⟨q,p,⟨cq.2.1,cq.1,⟨cq.2.1,cq.2.2.2.1⟩,fun t => t.2 cq.2.2.1,E.symm cq.2.2.2.2⟩,?_⟩
      rintro a b ⟨wa,wb,ra,nb,ab⟩
      have db : D b := Classical.byContradiction fun h => nb ⟨wb,h⟩
      exact (cut.2 b a ⟨wb,wa,db,ra.2,E.symm ab⟩).symm
    · refine ⟨i,j,⟨he.1.1.1,he.1.2.1.1,he.1.2.2⟩,?_⟩
      rintro a b ⟨wa,wb,za,nb,ab⟩
      have ra := tail.sub za
      have db : ¬ D b := by
        intro t
        have eq := (cut.2 b a ⟨wb,wa,t,ra.2,E.symm ab⟩).2
        exact nq (eq ▸ za)
      exact he.2 a b ⟨ra,⟨wb,db⟩,za,nb,ab⟩

def select (T : Hierarchy V) (ok : Region V → Prop) : Hierarchy V where
  block := T.block
  rule D := T.rule D ∧ ok D
  member h := T.member h.1
  nested := T.nested
  refine := T.refine

def protect (T : Hierarchy V) (y : V) := select T (fun D => ¬ D y)
def off (T : Hierarchy V) (J : Region V) := select T (fun D => Away D J)

def plus (E : Graph V) (x y : V) : Graph V where
  edge i j := E.edge i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  symm := by
    rintro i j (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .inl (E.symm h)
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)

theorem plus_comm (E : Graph V) (x y : V) : plus E x y = plus E y x := by
  unfold plus
  congr 1
  funext i j
  exact propext ⟨fun h => h.imp_right Or.symm, fun h => h.imp_right Or.symm⟩

theorem Leaf.transfer (hb : Leaf E U B)
    (eq : ∀ ⦃p q⦄, U p → U q → B p → ¬ B q → (E.edge p q ↔ G.edge p q)) :
    Leaf G U B := by
  obtain ⟨i,j,⟨ui,uj,bi,bj,ij⟩,he⟩ := hb
  refine ⟨i,j,⟨ui,uj,bi,bj,(eq ui uj bi bj).mp ij⟩,?_⟩
  rintro p q ⟨up,uq,bp,bq,pq⟩
  exact he p q ⟨up,uq,bp,bq,(eq up uq bp bq).mpr pq⟩

/-- Stability before removing an edge forces each newly exposed cut to
separate its two endpoints. -/
theorem plus_mark (stable : Stable T (plus E x y) U) : Marked (protect T y) E U x := by
  intro B rb lb
  apply Classical.byContradiction
  intro nx
  apply stable rb.1
  apply lb.transfer
  intro p q _ _ bp _
  refine ⟨fun h => .inl h,?_⟩
  rintro (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact h
  · exact (nx bp).elim
  · exact (rb.2 bp).elim

theorem separating (stable : Stable T (plus E x y) U)
    (rb : T.rule B) (lb : Leaf E U B) : ¬ B x ∨ ¬ B y := by
  by_cases nx : B x
  · right
    intro by'
    apply stable rb
    apply lb.transfer
    intro p q _ _ _ bq
    refine ⟨fun h => .inl h,?_⟩
    rintro (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact h
    · exact (bq by').elim
    · exact (bq nx).elim
  · exact .inl nx

theorem rotated_mark (stable : Stable T (plus E x y) U)
    {x' : V} (cut : Exit E U J r x') :
    Marked (off T J) (relink E J y x) U x' := by
  intro B rb leaf
  apply Classical.byContradiction
  intro nb
  apply stable rb.1
  apply leaf.transfer
  intro p q up uq bp bq
  have jp : ¬ J p := fun t => rb.2 bp t
  constructor
  · rintro (⟨_,e⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .inl e
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
  · rintro (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have jq : ¬ J q := by
        intro t
        have pp := (cut.2 q p ⟨uq,up,t,jp,E.symm e⟩).2
        exact nb (pp ▸ bp)
      exact .inl ⟨iff_of_false jp jq,e⟩
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)

/-- The first phase ends at J. A proper remainder would be a pendant
region covered by wholly removed pruning blocks, hence still prunable. -/
theorem phase_end (vs : List V) (all : ∀ v, v ∈ vs) (live : Live (off T J) G U)
    (cut : Exit G U J y x) (ju : Sub J U) (cv : ∀ v, U v → ¬ J v → Covered T J v)
    (run : Blocks (off T J) G U F) (stable : Stable (off T J) G F) : F = J := by
  have jf : Sub J F := by
    clear live cut cv stable
    induction run with
    | stop => exact ju
    | cut d _ _ ih => exact ih (fun _ j => ⟨ju j, fun t => d.2 t j⟩)
  have fu := run.sub
  have c := run.connected live.whole
  refine funext fun v => propext ⟨?_,fun t => jf t⟩
  intro fv
  apply Classical.byContradiction
  intro nv
  have fy := jf cut.1.2.2.1
  have fx := cut.flip.alive fu c fv nv fy
  have ex : Exit G F J y x := ⟨⟨fy,fx,cut.1.2.2⟩,
    fun _ _ h => cut.2 _ _ ⟨fu h.1,fu h.2.1,h.2.2⟩⟩
  have cover : CoveredInside (off T J) F (outside J) := by
    intro i fi ni
    obtain ⟨B,rb,bi,sep⟩ := cv i (fu fi) ni
    exact ⟨B,⟨rb,sep⟩,bi,fun _ t => sep t.2⟩
  obtain ⟨B,b,leaf⟩ := covered_leaf vs all (live.tree.restrict fu) c
    (fun _ d => run.connected (live.rules d ((off T J).member d) (fun _ t => t)))
    ⟨_,_,ex.flip⟩ cover
  exact stable b leaf

end Orienteering.Prune
