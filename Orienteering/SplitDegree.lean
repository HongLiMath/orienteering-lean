import Orienteering.SplitCross

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {l r η limit ε : Rat} {gs : List (Frame V)} {q : State V}
  {us ws : V → List (Atom V)} {D B X : Region V} {m : Nat} {js : List Job}
  {H K : Region V → Prop}

variable {w f : Wood V} {b : State V} {z : Frame V} {idle ac cs : Cells V}


theorem split_partition (h : History I A l fs s) (fixed : A x = true)
    (blocks : ∀ D, H D → T.block D) (rules : ∀ D, Piece fs H D → T.rule D)
    (conn : Connected w.graph (members xs) full) (root : x ∈ xs)
    (unique : NoRepeat w.links) (m : z ∈ fs)
    (part : Split H z.before (members xs) idle) :
    Partition T w.graph (members xs)
      (groups z.before (members xs) true) idle
      (boundaryEdges (groups z.before (members xs) true ++ idle) (w.induced xs)) := by
  have cold (D) (d : D ∈ idle) : Piece fs H D := by
    obtain ⟨_,B,mb,j,sub,maximal⟩ := (part.cold D).mp d
    obtain ⟨r,_,_,no,rfl⟩ := in_groups.mp mb
    exact ⟨j,_,(h.snapshot m).cold r (fun a => Bool.false_ne_true (no.mp a)),sub,maximal⟩
  refine ⟨?_,part.distinct,part.apart,fun D d => blocks _ (part.shared D d),
    fun D d => rules D (cold D d),?_,?_,?_⟩
  · obtain ⟨D,d,_⟩ := part.covers x root
    intro eq; simp [eq] at d
  · exact List.Pairwise.sublist List.filter_sublist
      (List.Pairwise.sublist List.filter_sublist unique)
  · rintro ⟨i,j⟩ e
    obtain ⟨link,ne⟩ := List.mem_filter.mp e
    obtain ⟨edge,hit⟩ := List.mem_filter.mp link
    have a : i ∈ xs ∧ j ∈ xs := of_decide_eq_true hit
    have sep : separated (groups z.before (members xs) true ++ idle) (i,j) := of_decide_eq_true ne
    exact ⟨a.1,a.2,.inl edge,part.covers _ a.1,part.covers _ a.2,sep⟩
  · intro D d
    obtain ⟨⟨v,fv,dv⟩,_⟩ := (part.cold _).mp d
    obtain ⟨_,B,rule,sub,_⟩ := cold _ d
    have avoid : ¬ D x := fun dx => h.safe fixed rule (sub dx)
    obtain ⟨i,j,c,_⟩ := conn D v x fv trivial root trivial dv avoid
    refine ⟨⟨i,j,c⟩,?_⟩
    rintro i j ⟨fi,fj,di,nj,e⟩
    have sep := separated_at part.apart (List.mem_append.mpr (.inr d)) di nj
    rcases e with ij | ji
    · exact .inl (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨ij,decide_eq_true ⟨fi,fj⟩⟩,decide_eq_true sep⟩)
    exact .inr (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨ji,decide_eq_true ⟨fj,fi⟩⟩,decide_eq_true (separate_flip sep)⟩)

/-- The active list is unchanged. Splitting cold cells changes neither
the charged chain nor the total incidence on that active list. -/
theorem split_rate (hist : History I A l fs s) (other : History I A r gs q)
    (fixed : A x = true) (eq : H = joint fs s gs q)
    (blocks : ∀ D, H D → T.block D) (rules : ∀ D, Piece fs H D → T.rule D)
    (keep : f.Retains H) (trace : Blocks T f.graph full M)
    (conn : Connected w.graph (members xs) full) (root : x ∈ xs)
    (unique : NoRepeat w.links)
    (p : Point T f.graph w.graph M (members xs) S v)
    (m : z ∈ fs) (good : SharedActive H z.before (members xs)) :
    period z.before z.move.1 (fun D => count D (w.induced xs)) +
      2 * period z.before z.move.1 (onChain S v) ≤
      2 * period z.before z.move.1 (met (members xs)) := by
  have a := hist.snapshot m
  obtain ⟨ds,d⟩ := split_exists a.sound hist other eq good
  have part := split_partition hist fixed blocks rules conn root unique m d
  have hit : ∀ e ∈ w.induced xs, members xs e.1 ∧ members xs e.2 :=
    fun _ m => by unfold members; exact of_decide_eq_true (List.mem_filter.mp m).2
  rw [boundary_rate d _ hit,chain_rate a.sound _ p.live,met_rate]
  have b := p.degree part (fun D m => trace.connected (keep (d.shared D m)))
  have ub := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr b) a.delay
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc] at ub
  exact ub

end

end Orienteering.Growth.Param
