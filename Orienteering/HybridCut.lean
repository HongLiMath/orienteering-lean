import Orienteering.HybridRecord

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

namespace Wood
variable {f b : Wood V} {p q a c y : V} {D J K : Region V}

structure Tree (f : Wood V) : Prop where
  acyclic : Forest f.graph full
  spanning : Connected f.graph full full
  distinct : NoRepeat f.links
  simple : ∀ ⦃i j⦄, f.graph.edge i j → i ≠ j

def empty (V : Type) : Wood V := ⟨id,[]⟩

omit [DecidableEq V] in
theorem singleton (G : Prune.Graph V) (v : V) : Connected G full (one v) := by
  intro _ i j _ iv _ jv pi nj
  have e : i = j := Eq.trans iv (Eq.symm jv)
  exact (nj (e ▸ pi)).elim

omit [DecidableEq V] in
theorem valid_empty (V : Type) : Valid (empty V) := by
  constructor
  · intro i j h; simp [graph,empty] at h
  · intro i; exact singleton _ i
  · intro B D _ _ _ i j u v _ _ _ _ _ _ _ _ h; simp [graph,empty] at h
  · exact .nil

/-- Deleting vertex q exposes the side containing p of the fundamental
cut of the tree edge pq. We only need one scan to label that side. -/
def eraseVertex (I : Instance V) (f : Wood V) (q : V) :=
  scan I (empty V) (f.links.filter fun e => decide (e.1 ≠ q ∧ e.2 ≠ q))

def side (I : Instance V) (f : Wood V) (p q : V) := (eraseVertex I f q).part p

theorem erase_edge (h : (eraseVertex I f q).graph.edge i j) :
    f.graph.edge i j ∧ i ≠ q ∧ j ≠ q := by
  rcases origins h with old | e | e
  · simp [empty,graph] at old
  · exact ⟨.inl (List.mem_filter.mp e).1,of_decide_eq_true (List.mem_filter.mp e).2⟩
  obtain ⟨m,r⟩ := List.mem_filter.mp e
  obtain ⟨a,b⟩ : j ≠ q ∧ i ≠ q := of_decide_eq_true r
  exact ⟨.inr m,b,a⟩

theorem erase_kept (I : Instance V) (h : f.graph.edge i j) (a : i ≠ q) (b : j ≠ q) :
    (eraseVertex I f q).name i = (eraseVertex I f q).name j := by
  unfold eraseVertex
  rcases h with e | e
  · exact scan_covers I _ (List.mem_filter.mpr ⟨e,decide_eq_true ⟨a,b⟩⟩)
  exact (scan_covers I _ (List.mem_filter.mpr ⟨e,decide_eq_true ⟨b,a⟩⟩)).symm

theorem Tree.cut (h : Tree f) (I : Instance V) (e : f.graph.edge p q) :
    Exit f.graph full (side I f p q) p q := by
  have c : Connected (eraseVertex I f q).graph full (side I f p q) :=
    ((valid_empty V).scan I _).connected p
  have nq : ¬ side I f p q q := by
    intro sq
    obtain ⟨i,j,⟨_,_,eq,_,ij⟩,_⟩ := c (one q) q p trivial sq trivial rfl rfl (h.simple e)
    exact (erase_edge ij).2.1 eq
  have t := connected_more (b := f) c (fun _ _ ij => (erase_edge ij).1)
  refine ⟨⟨trivial,trivial,rfl,nq,e⟩,?_⟩
  rintro i j ⟨_,_,si,nj,ij⟩
  have iq : i ≠ q := by rintro rfl; contradiction
  have jq : j = q := Classical.byContradiction fun a =>
    nj ((erase_kept I ij iq a).symm.trans si)
  exact h.acyclic (side I f p q) (one q) (by intro v sv eq; change v = q at eq; subst v; contradiction) t (singleton _ q)
    p q i j trivial trivial trivial trivial rfl rfl si jq e ij

end Wood

end Orienteering.Growth.Param
