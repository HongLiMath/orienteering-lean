import Orienteering.MixEarly

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Mix
open Restricted
variable {b a : Wood V} {l r η limit : Rat} {u : Rat} {js : List Job} {m k : Nat}
  {pre post ds : List (Frame V)} {d : Frame V} {c : V → V} {C B X : Region V}

open Classical
noncomputable section
variable {ac cs cold rest : Cells V} {J : Region V → Prop} {anchors : List V}
  {ε : Rat} {K Y : Region V} {g : Wood V} {n : Nat}


theorem idle_avoids (hist : History I A lam fs s) (paths : Anchored I A H anchors)
    (mem : d ∈ fs) (le : Later q d.before) (m : Merged q H)
    (p : Split J d.before F rest) (md : D ∈ rest) : ¬ hits (onPath H) D := by
  obtain ⟨_,C,n,_,sub,_⟩ := (p.cold _).mp md
  obtain ⟨r,_,_,off,rfl⟩ := in_groups.mp n
  rintro ⟨i,used,di⟩
  obtain ⟨j,_,fixed,eq⟩ := paths i used
  have alive := always_active (hist.snapshot mem).sound fixed
  have same : d.before.rep j = d.before.rep r := (le (m.rep eq)).symm.trans (sub di)
  unfold State.active at alive off
  rw [same] at alive
  exact Bool.false_ne_true (off.mp alive)

theorem all_closed (hist : History I A lam fs s) (paths : Anchored I A H anchors)
    (mem : d ∈ fs) (le : Later q d.before) (m : Merged q H)
    (p : Split J d.before F rest) (md : D ∈ groups d.before F true ++ rest) :
    Closed H D := by
  rcases List.mem_append.mp md with a | a
  · obtain ⟨r,_,_,_,rfl⟩ := in_groups.mp a
    exact fun e a => by simp only [State.cell,le (m e a)]
  exact Closed.outside (idle_avoids hist paths mem le m p a)

/-- Once each prescribed trip is contained in a growth cell, the
usual partition argument applies to the induced tree, seed edges included. -/
theorem partition (hist : History I A lam fs s) (fixed : A x = true)
    (paths : Anchored I A H anchors) (mem : d ∈ fs) (le : Later q d.before) (m : Merged q H)
    (p : Split J d.before (members xs) rest) (h : Step I A H f g xs)
    (blocks : ∀ D, J D → Closed H D → T.block D)
    (rules : ∀ D, Piece fs J D → ¬ hits (onPath H) D → T.rule D) :
    Partition T g.graph (members xs)
      (groups d.before (members xs) true) rest
      (boundaryEdges (groups d.before (members xs) true ++ rest) (g.induced xs)) := by
  have root := h.pins fixed
  refine ⟨?_,p.distinct,p.apart,
    fun _ a => blocks _ (p.shared _ a) (all_closed hist paths mem le m p a),
    fun _ a => rules _ (fragment hist mem p a) (idle_avoids hist paths mem le m p a),?_,?_,?_⟩
  · obtain ⟨D,a,_⟩ := p.covers x root
    exact List.ne_nil_of_mem a
  · exact List.Pairwise.sublist List.filter_sublist
      (List.Pairwise.sublist List.filter_sublist h.distinct)
  · rintro ⟨i,j⟩ e
    obtain ⟨link,ne⟩ := List.mem_filter.mp e
    obtain ⟨edge,hit⟩ := List.mem_filter.mp link
    have a : i ∈ xs ∧ j ∈ xs := of_decide_eq_true hit
    have sep : separated (groups d.before (members xs) true ++ rest) (i,j) := of_decide_eq_true ne
    exact ⟨a.1,a.2,.inl edge,p.covers _ a.1,p.covers _ a.2,sep⟩
  · intro D a
    obtain ⟨⟨v,fv,dv⟩,_⟩ := (p.cold _).mp a
    obtain ⟨_,B,rule,sub,_⟩ := fragment hist mem p a
    have avoid : ¬ D x := fun dx => hist.safe fixed rule (sub dx)
    obtain ⟨i,j,c,_⟩ := h.whole D v x fv trivial root trivial dv avoid
    refine ⟨⟨i,j,c⟩,?_⟩
    rintro i j ⟨fi,fj,di,nj,e⟩
    have sep := separated_at p.apart (List.mem_append.mpr (.inr a)) di nj
    rcases e with ij | ji
    · exact .inl (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨ij,decide_eq_true ⟨fi,fj⟩⟩,decide_eq_true sep⟩)
    exact .inr (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨ji,decide_eq_true ⟨fj,fi⟩⟩,decide_eq_true (separate_flip sep)⟩)


end

end Mix

end Orienteering.Growth.Completion
