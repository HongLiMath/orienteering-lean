import Orienteering.MixCold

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


theorem Groups.virtual (r : Groups H q w) (eq : (seed I H).name i = (seed I H).name j) :
    w.name i = w.name j := by
  apply Wood.monochrome (seed_valid I H) _ _ eq
  intro a b e
  rcases initial_edge e with m | m
  · exact r.1.2 _ m
  exact (r.1.2 _ m).symm

theorem classes_cover (r : Groups H q w) (a : Sound I A q)
    (p : Split J q F rest) (paths : Anchored I A H anchors)
    (pins : ∀ ⦃u⦄, A u = true → F u) (mem : F v) :
    ∃ D ∈ classes w q H anchors F (separate H q rest), D v := by
  by_cases touch : hits (onPath H) (q.cell v)
  · obtain ⟨u,used,eq⟩ := touch
    obtain ⟨z,mz,az,conn⟩ := paths u used
    have rep : q.cell z ∈ counted q H anchors F :=
      List.mem_filter.mpr ⟨live_cell a (pins az) az,decide_eq_true fun disc => disc.2 ⟨z,mz,rfl⟩⟩
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q.cell z,rep,rfl⟩)),
      z,rfl,(r.1.1 eq).symm.trans (r.virtual conn)⟩
  obtain ⟨D,m,dv⟩ := p.covers v mem
  rcases List.mem_append.mp m with m | m
  · obtain ⟨u,_,_,_,rfl⟩ := in_groups.mp m
    have rep : q.cell u ∈ counted q H anchors F := by
      apply List.mem_filter.mpr
      refine ⟨m,decide_eq_true fun disc => ?_⟩
      obtain ⟨i,hi,eq⟩ := disc.1
      exact touch ⟨i,hi,Eq.trans eq (Eq.symm dv)⟩
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q.cell u,rep,rfl⟩)),v,dv,rfl⟩
  obtain ⟨_,C,n,_,sub,_⟩ := (p.cold _).mp m
  obtain ⟨u,_,_,_,rfl⟩ := in_groups.mp n
  refine ⟨D,List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨m,decide_eq_true ?_⟩)),dv⟩
  rintro i di ⟨z,hz,eq⟩
  exact touch ⟨z,hz,Eq.trans eq (Eq.trans (sub di) (Eq.symm (sub dv)))⟩

theorem classes_connected (a : Aligned I H q f) (r : Groups H q w)
    (aux : ∀ D ∈ separate H q rest, Connected f.graph full D)
    (m : D ∈ classes w q H anchors F (separate H q rest)) :
    Connected f.graph full D := by
  rcases List.mem_append.mp m with m | m
  · obtain ⟨v,_,rfl⟩ := active_class m r
    exact (a.at_groups r).1 v
  exact aux D m

theorem combined (p : Split J q F rest) (H : Pairs V) :
    (groups q F true ++ separate H q rest).Nodup ∧
    Apart (groups q F true ++ separate H q rest) := by
  have sub : (groups q F true ++ separate H q rest).Sublist (groups q F true ++ rest) :=
    List.Sublist.append_left List.filter_sublist _
  exact ⟨p.distinct.sublist sub,fun _ _ a b => p.apart (sub.subset a) (sub.subset b)⟩

theorem crosses (a : Aligned I H q f) (r : Groups H q w)
    (p : Split J q F rest) (e : f.graph.edge i j) (pay : (seed I H).name i ≠ (seed I H).name j)
    (exit : exits (groups q F true ++ separate H q rest) (i,j)) (anchors : List V) :
    separated (classes w q H anchors F (separate H q rest)) (i,j) := by
  rintro B m bi bj
  obtain ⟨D,n,diff⟩ := exit
  change ¬ (D i ↔ D j) at diff
  have use : ∀ C ∈ groups q F true ++ separate H q rest, C i → C j → False := by
    intro C u ci cj
    by_cases eq : C = D
    · subst C; exact diff (iff_of_true ci cj)
    have dis := (combined p H).2 u n eq
    exact diff (iff_of_false (dis ci) (dis cj))
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp n with n | n
    · obtain ⟨v,_,_,_,rfl⟩ := in_groups.mp n
      obtain ⟨z,_,rfl⟩ := active_class m r
      have ne : q.rep i ≠ q.rep j := fun eq => diff (by simp only [State.cell,eq])
      exact (a.at_groups r).2 e pay ne (Eq.trans bi (Eq.symm bj))
    have dis := disjoint r p n m
    exact diff (iff_of_false (fun di => dis di bi) (fun dj => dis dj bj))
  exact use _ (List.mem_append.mpr (.inr m)) bi bj


end

end Mix

end Orienteering.Growth.Completion
