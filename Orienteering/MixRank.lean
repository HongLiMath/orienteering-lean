import Orienteering.MixEdges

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


theorem rank (h : Step I A H f g xs) (fixed : A x = true)
    (a : Sound I A q) (p : Split J q (members xs) rest)
    (align : Aligned I H q f) (paths : Anchored I A H anchors)
    (keep : ∀ D ∈ separate H q rest, Connected f.graph full D) :
    (leaving (groups q (members xs) true ++ separate H q rest) (paid I H g xs)).length ≤
      (counted q H anchors (members xs)).length + (separate H q rest).length := by
  obtain ⟨w,r,_⟩ := align.here
  obtain ⟨u,z,extra⟩ := h.extra
  have cover := fun v (m : members xs v) => classes_cover r a p paths h.pins m
  obtain ⟨_,m,_⟩ := cover x (h.pins fixed)
  have size : (classes w q H anchors (members xs) (separate H q rest)).length =
      (counted q H anchors (members xs)).length + (separate H q rest).length := by
    rw [classes,List.length_append,List.length_map]
  rw [← size]
  refine extra_rank (x := u) (y := z) h.tree.acyclic (List.ne_nil_of_mem m) (classes_apart r p _)
    (fun _ b => classes_connected align r keep b)
    (List.Pairwise.sublist List.filter_sublist (List.Pairwise.sublist List.filter_sublist h.distinct))
    ?_ ?_
  · rintro ⟨i,j⟩ me e
    obtain ⟨link,out⟩ := leaves.mp me
    obtain ⟨_,mi,mj,ne⟩ := paid_iff.mp link
    exact ⟨trivial,trivial,e,cover _ mi,cover _ mj,crosses align r p e ne out _⟩
  rintro ⟨i,j⟩ me
  exact extra (.inl (paid_iff.mp (leaves.mp me).1).1)

theorem boundary (h : Step I A H f g xs) (root : x ∈ xs)
    (out : ¬ D x) (met : hits (members xs) D) (guard : ¬ hits (onPath H) D)
    (mem : D ∈ cs) :
    Boundary g.graph (members xs) (leaving cs (paid I H g xs)) D := by
  obtain ⟨v,fv,dv⟩ := met
  obtain ⟨i,j,c,_⟩ := h.whole D v x fv trivial root trivial dv out
  refine ⟨⟨i,j,c⟩,?_⟩
  rintro i j ⟨mi,mj,di,nj,e⟩
  have ne : (seed I H).name i ≠ (seed I H).name j :=
    fun eq => guard ⟨i,Completion.used (h.inside e eq),di⟩
  rcases e with e | e
  · exact .inl (leaves.mpr ⟨paid_iff.mpr ⟨e,mi,mj,ne⟩,D,mem,fun eq => nj (eq.mp di)⟩)
  exact .inr (leaves.mpr ⟨paid_iff.mpr ⟨e,mj,mi,ne.symm⟩,D,mem,fun eq => nj (eq.mpr di)⟩)


end

end Mix

end Orienteering.Growth.Completion
