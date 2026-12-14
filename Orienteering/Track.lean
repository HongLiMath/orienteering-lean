import Orienteering.Branch

namespace Orienteering.Prune

variable {V : Type} {T : Hierarchy V} {E G : Graph V} {U F S A B J : Region V} {x y r : V}

/-- While a part A is being peeled, every connected set through the
original mark x that still has a live vertex intersects A. The mark
itself need not still be live. -/
def Tracks (T : Hierarchy V) (G : Graph V) (U : Region V) (x : V)
    (F : Region V) (v : V) :=
  ∃ A, AtLeaf T G U F A v ∧
    ∀ C, Connected G U C → C x → ∀ z, F z → C z → ∃ w, A w ∧ C w

theorem Blocks.track (vs : List V) (all : ∀ v, v ∈ vs)
    (h : Blocks T G U J) (live : Live T G U) (root : U r) (safe : Safe T r)
    (ux : U x) (mark : Marked T G U x) : Steps (Tracks T G U x) U J := by
  induction h generalizing x with
  | stop => exact .stop _
  | @cut U A J a la tail ih =>
    have first : Steps (Tracks T G U x) U (rest U A) :=
      (live.peelFixed vs all root safe a la).weaken (fun _ t => t)
        (fun _ _ p => ⟨A,p,fun _ _ cx _ _ _ => ⟨x,mark a la,cx⟩⟩)
    have ax := mark a la
    have part := live.part root safe a la
    obtain ⟨p,q,e⟩ := la
    have next : Marked T G (rest U A) q :=
      fun _ b l => part.mark (fun d _ => live.rules d (T.member d) (fun _ t => t))
        e b (fun _ _ => trivial) l
    have more := ih (live.remove root safe a ⟨p,q,e⟩) ⟨root,safe a⟩
      ⟨e.1.2.1,e.1.2.2.2.1⟩ next
    apply first.thenDo
    apply more.weaken (fun _ t => t)
    intro W v sub _ step
    obtain ⟨D,d,hits⟩ := step
    refine ⟨D,⟨⟨d.live,d.inside,d.leaf,d.mark,?_⟩,d.rule,d.allMarks⟩,?_⟩
    · intro w uw wn
      by_cases aw : A w
      · exact .inl ⟨A,a,aw,fun _ z t => (sub t).2 z⟩
      · exact d.chain ⟨uw,aw⟩ wn
    · intro C c cx z wz cz
      have cq := (e.hits c ux cx ax (sub wz).1 cz (sub wz).2).2
      exact hits C (c.remove e) cq z wz cz

/-- An occupied hierarchy block meeting both parts of the reference tree
strictly contains the entire deletion block, not just the next leaf. -/
def Spanning (T : Hierarchy V) (E : Graph V) (U J F A : Region V) :=
  ∀ ⦃B⦄, T.block B → Connected E U B →
    (∃ i, F i ∧ B i ∧ J i) → (∃ j, F j ∧ B j ∧ ¬ J j) → Sub A B ∧ ¬ Sub B A

def Positioned (T : Hierarchy V) (E G : Graph V) (U J F : Region V) (v : V) :=
  ∃ A, AtLeaf T G U F A v ∧ Spanning T E U J F A

theorem spans_of_track (ref : Exit E U J x y) (eq : InsideEq E G U J)
    (sub : Sub F U) (rule : (off T J).rule A)
    (hits : ∀ C, Connected G U C → C y → ∀ z, F z → C z → ∃ w, A w ∧ C w) :
    Spanning T E U J F A := by
  rintro B b conn ⟨i,fi,bi,ji⟩ ⟨j,fj,bj,nj⟩
  have by' := (ref.hits conn (sub fi) bi ji (sub fj) bj nj).2
  have cg : Connected G U (both (rest U J) B) :=
    eq.conn ((conn.remove ref).restrict (fun _ t => t.1))
      (fun _ _ _ _ l r' => iff_of_false l.1.2 r'.1.2)
  obtain ⟨w,aw,_,bw⟩ := hits _ cg ⟨⟨ref.1.2.1,ref.1.2.2.2.1⟩,by'⟩ j fj ⟨⟨sub fj,nj⟩,bj⟩
  have strict : ¬ Sub B A := fun ba => rule.2 (ba bi) ji
  rcases T.nested (T.member rule.1) b with ab | ba | sep
  · exact ⟨ab,strict⟩
  · exact (strict ba).elim
  · exact (sep aw bw).elim

end Orienteering.Prune
