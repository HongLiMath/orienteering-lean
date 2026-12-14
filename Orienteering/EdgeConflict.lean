import Orienteering.EdgeAlign
import Orienteering.HybridApply

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

def Conflict (fs : List (Frame V)) (s : State V) (b : Wood V) :=
  ∃ D, Block fs s D ∧ ¬ Connected b.graph full D

theorem link_obstruction (h : History I A lam fs s) (m : (u,z) ∈ alternatives b fs) :
    b.graph.edge u z ∨ ((u,z) ∈ Growth.links fs ∧ Conflict fs s b) := by
  induction h with
  | beginRun => simp [alternatives] at m
  | @event fs s o prev ok ih =>
    have fromOld (a : (u,z) ∈ alternatives b fs) :
        b.graph.edge u z ∨ ((u,z) ∈ Growth.links (fs ++ [⟨s,o⟩]) ∧
          Conflict (fs ++ [⟨s,o⟩]) (step I s o) b) := by
      rcases ih a with e | ⟨old,D,d,k⟩
      · exact .inl e
      exact .inr ⟨by simpa only [Growth.links,List.filterMap_append] using List.mem_append_left (Growth.links [⟨s,o⟩]) old,
        D,block_old _ d,k⟩
    obtain ⟨t,d⟩ := o
    cases d with
    | deactivate => exact fromOld (by simpa [alternatives] using m)
    | join x y =>
      have aux : (u,z) ∈ alternatives b fs ∨ (u,z) = chooseLink b s x y := by
        simpa [alternatives] using m
      rcases aux with old | eq
      · exact fromOld old
      have a := choose_spec b s x y
      rw [← eq] at a
      rcases a.2.2 with edge | ⟨same,none⟩
      · exact .inl edge
      cases same
      refine .inr ⟨by rw [links_next]; simp,
        (step I s (t,.join u z)).cell u,current ..,?_⟩
      rw [cell_join]
      intro connected
      have ne := (edge_time (chosen_link ok)).1
      have notin : ¬ s.cell u z := fun e => ne (Eq.symm e)
      obtain ⟨i,j,⟨_,_,si,nj,e⟩,_,vj⟩ :=
        connected (s.cell u) u z trivial (.inl rfl) trivial (.inr rfl) rfl notin
      exact none i j si (vj.resolve_left nj) e

theorem align_origin (h : History I A lam fs s) (edge : (align I b fs).graph.edge u z) :
    b.graph.edge u z ∨ ((Growth.graph fs).edge u z ∧ Conflict fs s b) := by
  rcases origins edge with e | a | a
  · simp [empty,graph] at e
  · rcases link_obstruction h a with e | ⟨m,c⟩
    · exact .inl e
    exact .inr ⟨.inl m,c⟩
  rcases link_obstruction h a with e | ⟨m,c⟩
  · exact .inl (b.graph.symm e)
  exact .inr ⟨.inr m,c⟩

theorem align_tree (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam) (goal : Tree b) :
    Tree (align I b (run I A lam).periods) := by
  have h := (record I A pos).1
  have valid : Valid (align I b (run I A lam).periods) := (valid_empty V).scan _ _
  have eq : (run I A lam).last.cell x = full := by
    funext v; exact propext (iff_of_true (connected I pos fixed v) trivial)
  have c := align_block h b (current _ _ x)
  rw [eq] at c
  refine ⟨valid.forest,c,valid.distinct,?_⟩
  intro u z e
  rcases align_origin h e with a | ⟨a,_⟩
  · exact goal.simple a
  exact no_loop h a

theorem align_exact (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (goal : Tree b)
    (shared : ∀ ⦃D⦄, Block (run I A lam).periods (run I A lam).last D → Connected b.graph full D) :
    (align I b (run I A lam).periods).graph = b.graph := by
  symm
  apply goal.unique (align_tree I fixed pos goal) I
  intro u z e
  rcases align_origin (record I A pos).1 e with a | ⟨_,D,d,no⟩
  · exact a
  exact (no (shared d)).elim

theorem align_size (I : Instance V) (b : Wood V) (fs : List (Frame V)) :
    (align I b fs).links.length ≤ fs.length := by
  have le := scan_length I (empty V) (alternatives b fs)
  change _ ≤ 0 + _ at le
  rw [Nat.zero_add] at le
  exact Nat.le_trans le (List.length_filterMap_le ..)

end Wood

end Orienteering.Growth.Param
