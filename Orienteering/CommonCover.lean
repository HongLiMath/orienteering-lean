import Orienteering.CommonLists

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

theorem singleton_block (h : History I A l fs s) (x : V) : Block fs s (one x) := by
  induction h with
  | beginRun => exact current _ _ _
  | event _ _ ih => exact block_old _ ih

omit [DecidableEq V] in
theorem largest_inside (I : Instance V) (has : H (one x)) (bx : B x) :
    ∃ D, H D ∧ D x ∧ Prune.Sub D B ∧
      ∀ C, H C → Prune.Sub C B → Prune.Sub D C → Prune.Sub C D := by
  suffices go : ∀ n D, H D → D x → Prune.Sub D B → I.vertices.length - number I.vertices D ≤ n →
      ∃ D, H D ∧ D x ∧ Prune.Sub D B ∧
        ∀ C, H C → Prune.Sub C B → Prune.Sub D C → Prune.Sub C D from
    go _ _ has rfl (fun _ e => (show _ = x from e).symm ▸ bx) (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro D d dx sub size
    by_cases larger : ∃ C, H C ∧ Prune.Sub C B ∧ Prune.Sub D C ∧ ∃ v, C v ∧ ¬ D v
    · obtain ⟨C,c,cb,dc,v,cv,nv⟩ := larger
      have lt := number_strict I.vertices dc (I.complete v) cv nv
      have le : number I.vertices C ≤ I.vertices.length := List.length_filter_le _ _
      exact ih _ (show I.vertices.length - number I.vertices C < n by omega)
        C c (dc dx) cb (Nat.le_refl _)
    exact ⟨D,d,dx,sub,fun C c cb dc v cv => Classical.byContradiction
      fun nv => larger ⟨C,c,cb,dc,v,cv,nv⟩⟩

omit [DecidableEq V] in
theorem cover_piece (I : Instance V) (all : ∀ x, H (one x))
    (rule : Rule fs B) (bx : B x) : ∃ D, Piece fs H D ∧ D x ∧ Prune.Sub D B := by
  obtain ⟨D,d,dx,db,more⟩ := largest_inside I (all x) bx
  exact ⟨D,⟨d,B,rule,db,more⟩,dx,db⟩

theorem covered_rules (h : History I A l fs s) (g : History I A r gs q)
    (rule : Rule fs B ∨ Rule gs B) (bx : B x) :
    ∃ p ∈ commonRules I fs s gs q, accepts p x ∧ Prune.Sub (accepts p) B := by
  have single (z) : joint fs s gs q (one z) := ⟨singleton_block h z,singleton_block g z⟩
  have sub : ∃ D, pieces fs gs (joint fs s gs q) D ∧ D x ∧ Prune.Sub D B := by
    rcases rule with a | a
    · obtain ⟨D,d,dx,db⟩ := cover_piece I single a bx
      exact ⟨D,.inl d,dx,db⟩
    obtain ⟨D,d,dx,db⟩ := cover_piece I single a bx
    exact ⟨D,.inr d,dx,db⟩
  obtain ⟨D,d,dx,db⟩ := sub
  obtain ⟨p,m,rfl⟩ := (commonRules_ok h g _).mp d
  exact ⟨p,m,dx,db⟩

omit [DecidableEq V] in
theorem piece_member (h : pieces fs gs H D) : H D := h.elim (fun t => t.1) (fun t => t.1)

theorem piece_safe (h : History I A l fs s) (g : History I A r gs q)
    (fixed : A x = true) (d : pieces fs gs H D) : ¬ D x := by
  rcases d with ⟨_,B,b,sub,_⟩ | ⟨_,B,b,sub,_⟩
  · exact fun dx => h.safe fixed b (sub dx)
  exact fun dx => g.safe fixed b (sub dx)

end Orienteering.Growth.Param
