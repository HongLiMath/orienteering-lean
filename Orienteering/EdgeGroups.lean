import Orienteering.LeafAll

namespace Orienteering.Growth.Param

open DP Prune Prune.Path Classical
noncomputable section
variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {s : State V} {A : V → Bool} {lam : Rat} {fs : List (Frame V)}
  {M S F : Region V} {x y v : V} {xs ys : List V} {es : Pairs V}
  {rows : V → List (Atom V)}

variable {w : Wood V} {q : State V} {z : Frame V}

theorem induced_cross {u v : V} :
    (u,v) ∈ crossing q (w.induced xs) ↔
      (u,v) ∈ w.links ∧ u ∈ xs ∧ v ∈ xs ∧ q.rep u ≠ q.rep v := by
  simp only [crossing,Wood.induced,List.mem_filter,decide_eq_true_eq]
  grind

theorem cross_induced (a : Sound I A q) {e : V × V}
    (m : e ∈ crossing q (w.induced xs)) :
    Cross w.graph (members xs) (groups q (members xs) true ++ groups q (members xs) false) e := by
  obtain ⟨u,v⟩ := e
  obtain ⟨link,mx,my,sep⟩ := induced_cross.mp m
  exact ⟨mx,my,.inl link,⟨_,covers a (F := members xs) mx,rfl⟩,⟨_,covers a (F := members xs) my,rfl⟩,
    by
      intro C mc cu cv
      obtain ⟨z,_,_,rfl⟩ := in_partition.mp mc
      exact sep (Eq.trans cu (Eq.symm cv))⟩

theorem boundary_induced {r : V} (conn : Connected w.graph (members xs) full)
    (kept : r ∈ xs) (avoid : ¬ q.cell x r) (met : hits (members xs) (q.cell x)) :
    Boundary w.graph (members xs) (crossing q (w.induced xs)) (q.cell x) := by
  obtain ⟨z,mz,cz⟩ := met
  obtain ⟨u,v,c,_⟩ := conn (q.cell x) z r mz trivial kept trivial cz avoid
  refine ⟨⟨u,v,c⟩,?_⟩
  rintro i j ⟨iF,jF,ci,cj,e⟩
  have ne : q.rep i ≠ q.rep j := fun eq => cj (eq.symm.trans ci)
  rcases e with ij | ji
  · exact .inl (induced_cross.mpr ⟨ij,iF,jF,ne⟩)
  exact .inr (induced_cross.mpr ⟨ji,jF,iF,ne.symm⟩)


theorem group_selected (h : History I A lam fs s) (fixed : A x = true)
    (conn : Connected w.graph (members xs) full) (root : x ∈ xs)
    (unique : NoRepeat w.links)
    (m : z ∈ fs) :
    Partition h.hierarchy w.graph (members xs)
      (groups z.before (members xs) true) (groups z.before (members xs) false)
      (crossing z.before (w.induced xs)) := by
  have q := h.snapshot m
  refine ⟨?_,partition_nodup q.sound,partition_apart _ _,?_,?_,?_,
    fun e me => cross_induced q.sound me,?_⟩
  · have t := covers q.sound (F := members xs) root
    intro eq
    simp [eq] at t
  · intro C mem
    obtain ⟨r,_,_,rfl⟩ := in_partition.mp mem
    exact q.member r
  · intro C mem
    obtain ⟨r,_,_,cold,rfl⟩ := in_groups.mp mem
    exact q.cold r (by simp at cold; exact cold)
  · exact List.Pairwise.sublist List.filter_sublist
      (List.Pairwise.sublist List.filter_sublist unique)
  · intro C mem
    obtain ⟨r,_,met,cold,rfl⟩ := in_groups.mp mem
    have rule := q.cold r (by simp at cold; exact cold)
    exact boundary_induced conn root (h.safe fixed rule) met

def CloseEdges (I : Instance V) (fs : List (Frame V)) (w : Wood V) (err : Rat) :=
  ∀ ⦃i j⦄, w.graph.edge i j → I.d i j ≤ prices fs (across i j) + err

theorem charge_edges {err : Rat}
    (tight : CloseEdges I fs w err) (xs : List V) :
    cost I (w.induced xs) ≤ prices fs (fun D => count D (w.induced xs)) +
      ((w.induced xs).length : Rat) * err := by
  unfold prices
  simp only [incidence_swap]
  rw [swap fs (w.induced xs) (fun f e => period f.before f.move.1 (across e.1 e.2))]
  have near : ∀ e ∈ w.induced xs, I.d e.1 e.2 ≤ prices fs (across e.1 e.2) + err :=
    fun _ a => tight (.inl (List.mem_filter.mp a).1)
  unfold cost
  generalize w.induced xs = es at near ⊢
  induction es with
  | nil => simp [total,Rat.zero_mul,Rat.zero_add,Rat.le_refl]
  | cons e es ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp near
    specialize ih b
    unfold prices at a
    rw [total,total,List.length_cons,Rat.natCast_add]
    grind

end

end Orienteering.Growth.Param
