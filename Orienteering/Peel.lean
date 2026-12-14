import Orienteering.Part

namespace Orienteering.Prune

variable {V : Type} {U F S A B Z : Region V} {T : Hierarchy V} {E : Graph V}

def Covered (T : Hierarchy V) (F : Region V) (v : V) :=
  ∃ B, T.rule B ∧ B v ∧ Away B F

/-- The two invariants in Appendix B.2 hold at every intermediate
tree, immediately before the deletion of v. -/
structure Good (T : Hierarchy V) (E : Graph V) (U S F : Region V) (v : V) : Prop where
  live : F v
  inside : S v
  leaf : Leaf E F (one v)
  mark : ∀ ⦃B⦄, T.rule B → Sub B S → Leaf E F B → B v
  chain : ∀ ⦃w⦄, U w → ¬ F w → Covered T F w ∨ (S w ∧
    ∀ ⦃D z⦄, T.block D → Sub D S → D w → F z → D z → D v)

/-- A finite deletion sequence with an invariant at every step. -/
inductive Steps (P : Region V → V → Prop) : Region V → Region V → Prop where
  | stop (U) : Steps P U U
  | del {U Z v} : U v → P U v → Steps P (rest U (one v)) Z → Steps P U Z

theorem Steps.sub {P : Region V → V → Prop} (h : Steps P U Z) : Sub Z U := by
  induction h with
  | stop => exact fun _ hz => hz
  | del _ _ _ ih => exact fun _ hz => (ih hz).1

theorem Steps.thenDo {P : Region V → V → Prop} (h : Steps P U F)
    (k : Steps P F Z) : Steps P U Z := by
  induction h with
  | stop => exact k
  | del live step _ ih => exact .del live step (ih k)

/-- Extend the invariant using the initial and terminal sets.
Connectivity of every intermediate tree follows from leaf deletion. -/
theorem promote {P : Region V → V → Prop} (h : Steps (Good T E U S) F Z)
    (up : Sub F U) (conn : Connected E F full)
    (change : ∀ {W v}, Sub W U → Sub Z W → Connected E W full →
      Good T E U S W v → P W v) : Steps P F Z := by
  induction h with
  | stop => exact .stop _
  | @del F Z v live step tail ih =>
    refine .del live (change up (Steps.sub (.del live step tail)) conn step) ?_
    obtain ⟨x,y,he⟩ := step.leaf
    exact ih (fun _ hf => up hf.1) (conn.remove he) change

theorem Part.during (k : Part T E U S A)
    {v : V} (sub : Sub F U) (keep : Sub (rest U A) F)
    (conn : Connected E F full) (step : Good T E U A F v) :
    Good T E U S F v := by
  refine ⟨step.live,k.inside step.inside,step.leaf,?_,?_⟩
  · intro B rb b eb
    rcases T.nested k.block (T.member rb) with ab | ba | sep
    · exact ab step.inside
    · exact step.mark rb ba eb
    · obtain ⟨x,y,he⟩ := k.exit
      have fy := keep (v := y) ⟨he.1.2.1,he.1.2.2.2.1⟩
      have fx := he.alive sub conn step.live step.inside fy
      exact (k.noOther rb b sep (he.lift sep sub keep (.inl fx) eb)).elim
  · intro w uw fw
    rcases step.chain uw fw with covered | ⟨aw,chain⟩
    · exact .inl covered
    refine .inr ⟨k.inside aw,?_⟩
    intro D z hd _ dw fz dz
    rcases T.nested k.block hd with ad | da | sep
    · exact ad step.inside
    · exact chain hd da dw fz dz
    · exact (sep aw dw).elim

theorem Part.after (k : Part T E U S A) {v : V} (sub : Sub F (rest U A))
    (step : Good T E (rest U A) S F v) : Good T E U S F v := by
  refine ⟨step.live,step.inside,step.leaf,step.mark,?_⟩
  intro w uw fw
  by_cases aw : A w
  · rcases k.payment with r | spans
    · exact .inl ⟨A,r,aw,fun _ az fz => (sub fz).2 az⟩
    · refine .inr ⟨k.inside aw,?_⟩
      intro D z hd d dw fz dz
      exact spans hd uw aw dw (sub fz).1 (d dz) (sub fz).2 dz
        ⟨(sub step.live).1,step.inside⟩
  · exact step.chain ⟨uw,aw⟩ fw

theorem single (h : Ready T E U S) {v : V} (uv : U v) (sv : S v)
    (only : ∀ w, U w → S w → w = v) :
    Steps (Good T E U S) U (rest U S) := by
  have eq : rest U (one v) = rest U S := by
    funext w
    apply propext
    simp only [rest, one]
    constructor
    · exact fun h => ⟨h.1,fun sw => h.2 (only w h.1 sw)⟩
    · exact fun h => ⟨h.1,fun e => h.2 (e.symm ▸ sv)⟩
  refine .del (v := v) uv ⟨uv,sv,?_,?_,?_⟩ (by rw [eq]; exact .stop _)
  · obtain ⟨x,y,he⟩ := h.exit
    obtain ⟨ux,uy,sx,sy,xy⟩ := he.1
    refine ⟨x,y,⟨ux,uy,only x ux sx,fun hy => sy (hy.symm ▸ sv),xy⟩,?_⟩
    rintro a b ⟨ua,ub,av,bv,ab⟩
    exact he.2 a b ⟨ua,ub,av.symm ▸ sv,fun sb => bv (only b ub sb),ab⟩
  · rintro D _ d ⟨x,y,he⟩
    exact (only x he.1.1 (d he.1.2.2.1)) ▸ he.1.2.2.1
  · exact fun _ hw hn => (hn hw).elim

open Classical in
noncomputable def number (vs : List V) (A : Region V) : Nat :=
  (vs.filter (fun v => decide (A v))).length

theorem number_mono (vs : List V) (sub : Sub A B) :
    number vs A ≤ number vs B := by
  classical
  unfold number
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have rel : A v → B v := fun av => sub av
    simp only [List.filter_cons]
    split <;> split <;> grind

theorem number_strict (vs : List V) (sub : Sub A B) {z : V}
    (mem : z ∈ vs) (pos : B z) (neg : ¬ A z) :
    number vs A < number vs B := by
  classical
  induction vs with
  | nil => simp at mem
  | cons x xs ih =>
    have weak := number_mono xs sub
    have rel : A x → B x := fun ax => sub ax
    rw [List.mem_cons] at mem
    unfold number at *
    simp only [List.filter_cons]
    split <;> split <;> grind

/-- Every pendant block can be peeled vertex by vertex. The induction
parameter counts live vertices in S, not the depth of the hierarchy. -/
theorem peel (vs : List V) (all : ∀ v, v ∈ vs) (h : Ready T E U S) :
    Steps (Good T E U S) U (rest U S) := by
  suffices aux : ∀ m, ∀ {W D : Region V}, Ready T E W D → number vs (both W D) ≤ m →
      Steps (Good T E W D) W (rest W D) from aux _ h (Nat.le_refl _)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W D hd hm
    obtain ⟨x,y,he⟩ := hd.exit
    by_cases many : ∃ u v, W u ∧ D u ∧ W v ∧ D v ∧ v ≠ u
    · obtain ⟨A,part⟩ := pick_part hd many
      obtain ⟨q,wq,dq,aq⟩ := part.proper
      have smaller : number vs (both W A) < number vs (both W D) :=
        number_strict vs (fun _ ha => ⟨ha.1,part.inside ha.2⟩)
          (all q) ⟨wq,dq⟩ (fun h => aq h.2)
      have fst := ih _ (Nat.lt_of_lt_of_le smaller hm) (part.subready hd) (Nat.le_refl _)
      have first := promote (P := Good T E W D) fst (fun _ t => t) hd.whole
        (fun up keep conn step => part.during up keep conn step)
      obtain ⟨p,r,ep⟩ := part.exit
      have shorter : number vs (both (rest W A) D) < number vs (both W D) :=
        number_strict vs (fun _ ha => ⟨ha.1.1,ha.2⟩) (all p)
          ⟨ep.1.1,part.inside ep.1.2.2.1⟩ (fun h => h.1.2 ep.1.2.2.1)
      have rem := part.remaining hd
      have snd := ih _ (Nat.lt_of_lt_of_le shorter hm) rem (Nat.le_refl _)
      have last := promote (P := Good T E W D) snd (fun _ t => t) rem.whole
        (fun up _ _ step => part.after up step)
      have eq : rest (rest W A) D = rest W D := by
        funext v
        exact propext ⟨fun t => ⟨t.1.1,t.2⟩,
          fun t => ⟨⟨t.1,fun av => t.2 (part.inside av)⟩,t.2⟩⟩
      rw [eq] at last
      exact first.thenDo last
    · exact single hd he.1.1 he.1.2.2.1 (fun w uw sw => Classical.byContradiction
        (fun ne => many ⟨x,w,he.1.1,he.1.2.2.1,uw,sw,ne⟩))

end Orienteering.Prune
