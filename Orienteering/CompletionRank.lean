import Orienteering.CompletionIdle

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

/-- At the beginning of a frame the groups are precisely the components
of the forest obtained by scanning H followed by the preceding links. -/
structure Stage (I : Instance V) (H : Pairs V) (fs : List (Frame V))
    (q : State V) (w : Wood V) : Prop where
  cell : ∀ ⦃u v⦄, q.rep u = q.rep v → w.name u = w.name v
  virtual : ∀ ⦃u v⦄, (seed I H).name u = (seed I H).name v → w.name u = w.name v
  conn : ∀ u, Connected (finish I H fs).graph full (w.part u)
  sep : ∀ ⦃u v⦄, (finish I H fs).graph.edge u v → (seed I H).name u ≠ (seed I H).name v →
    q.rep u ≠ q.rep v → w.name u ≠ w.name v

theorem stage (h : History I A lam fs s) (H : Pairs V) {d : Frame V} (m : d ∈ fs) :
    ∃ w, Stage I H fs d.before w := by
  obtain ⟨pre,post,eq,hp⟩ := prefix_history h m
  rw [eq]
  exact ⟨finish I H pre,fun _ _ a => joins hp H a,fun _ _ a => Wood.scan_unites _ _ a,
    persists _ _ _ _,fun _ _ e => different hp e⟩

def Represents (w : Wood V) (F : Region V) (cs : Cells V) :=
  (∀ C ∈ cs, ∃ u, C = w.part u) ∧ (∀ v, F v → ∃ C ∈ cs, C v)

variable {h : History I A lam fs s} {cs : Cells V}

theorem rank (pres : ∀ D, Connected (finish I H fs).graph full D →
    Connected (finish I H fs).graph (members xs) D) (root : x ∈ xs) (r : Stage I H fs q w)
    (cover : Represents w (members xs) cs) :
    (crossing q (real I H fs xs)).length + 1 ≤ cs.length := by
  have distinct : NoRepeat (crossing q (real I H fs xs)) :=
    List.Pairwise.sublist List.filter_sublist
      (List.Pairwise.sublist List.filter_sublist (valid I H fs).distinct)
  have forest : Forest (finish I H fs).graph (members xs) :=
    (valid I H fs).forest.restrict (fun _ _ => trivial)
  refine forest_rank forest ?_ ?_ ?_ distinct ?_
  · obtain ⟨_,mem,_⟩ := cover.2 _ root
    exact List.ne_nil_of_mem mem
  · intro C D a b ne v cv dv
    obtain ⟨i,rfl⟩ := cover.1 _ a
    obtain ⟨j,rfl⟩ := cover.1 _ b
    have eq : w.name i = w.name j := Eq.trans (Eq.symm cv) dv
    exact ne (by funext u; simp only [Wood.part,eq])
  · intro C m
    obtain ⟨i,rfl⟩ := cover.1 C m
    exact pres _ (r.conn i)
  rintro ⟨u,v⟩ m
  obtain ⟨link,a,b,pay,ne⟩ := cuts_iff.mp m
  refine ⟨a,b,.inl link,cover.2 u a,cover.2 v b,?_⟩
  intro C m cu cv
  obtain ⟨i,rfl⟩ := cover.1 C m
  exact r.sep (.inl link) pay ne (Eq.trans cu (Eq.symm cv))

def liftCell (w : Wood V) (D : Region V) : Region V :=
  fun v => ∃ u, D u ∧ w.name v = w.name u

theorem lifted (r : Stage I H fs q w) (i : V) :
    liftCell w (q.cell i) = w.part i := by
  funext v
  apply propext
  constructor
  · rintro ⟨u,hu,eq⟩
    exact eq.trans (r.cell hu)
  intro m
  exact ⟨i,rfl,m⟩

end Orienteering.Growth.Completion
