import Orienteering.CommonPrices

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

/-- D is maximal among the retained blocks within one expired block. -/
def Piece (fs : List (Frame V)) (H : Region V → Prop) (D : Region V) :=
  H D ∧ ∃ B, Rule fs B ∧ Prune.Sub D B ∧
    ∀ C, H C → Prune.Sub C B → Prune.Sub D C → Prune.Sub C D

def lost (H : Region V → Prop) := fun D => ¬ H D ∧ D ≠ full

theorem piece_avoids (l : Ledger I A lam fs s us) (p : Piece fs H D) (dv : D v) :
    A v = false := by
  obtain ⟨_,B,b,sub,_⟩ := p
  exact (l.saturated _ b v (sub dv)).1

theorem piece_proper (l : Ledger I A lam fs s us) (p : Piece fs H D) (fixed : A x = true) :
    ¬ Inside H D full := by
  intro h
  have := piece_avoids l p (h.2 (v := x) trivial)
  exact Bool.noConfusion (fixed.symm.trans this)

/-- For a paying vertex in D, every price contributing to saturation
of the old rule is either inside D or absent from the shared family. -/
theorem piece_paid (h : History I A lam fs s) (l : Ledger I A lam fs s us)
    (fixed : A x = true) (sub : ∀ C, H C → Block fs s C)
    (p : Piece fs H D) (dv : D v) :
    lam * I.w v ≤ measured (Inside H D) us v + measured (lost H) us v := by
  obtain ⟨d,B,b,db,maximal⟩ := p
  have bound := (l.saturated _ b v (db dv)).2
  refine Rat.le_trans bound ?_
  unfold measured
  rw [← Prune.Path.add_sum]
  apply Prune.Path.compare_sum
  intro a m
  have pos := a.nonneg
  by_cases ab : Prune.Sub a.cell B
  · have notFull : a.cell ≠ full := by
      intro eq
      exact h.safe fixed b (ab (eq.symm ▸ (show full x from trivial)))
    by_cases keep : H a.cell
    · have ad : Prune.Sub a.cell D := by
        rcases h.nested (sub a.cell keep) (sub D d) with k | k | sep
        · exact k
        · exact maximal _ keep ab k
        exact (sep (l.valid v a m).2 dv).elim
      have ok : Inside H D a.cell := ⟨keep,ad⟩
      have no : ¬ lost H a.cell := fun z => z.1 keep
      simp only [internal,weightOf,if_pos ab,if_pos ok,if_neg no]
      grind
    have ok : lost H a.cell := ⟨keep,notFull⟩
    have no : ¬ Inside H D a.cell := fun z => keep z.1
    simp only [internal,weightOf,if_pos ab,if_pos ok,if_neg no]
    grind
  rw [internal,if_neg ab]
  unfold weightOf
  split <;> split <;> grind

omit [DecidableEq V] in
theorem lost_ok : Weights (weightOf (lost H)) := weight_ok (fun p => p.2 rfl)

/-- The whole missing mass can be bounded by a single measurement
at the two endpoints. No enumeration of the power set is involved. -/
theorem lost_bound (l : Ledger I A lam fs s us) (k : Ledger I A r gs q ws)
    (common : ∀ C, H C ↔ Block fs s C ∧ Block gs q C)
    (near : ∀ g, Weights g → Dist (prices fs g) (prices gs g) ε) :
    total (measured (lost H) us) I.vertices ≤ ε := by
  let out := fun D => Block fs s D ∧ lost H D
  have missing : prices gs (weightOf out) = 0 := by
    apply missing_total k
    exact fun C b e => e.2.1 ((common C).mpr ⟨e.1,b⟩)
  have le := (near _ (weight_ok (H := out) (fun e => e.2.2 rfl))).1
  rw [missing,Rat.zero_add,← measured_sum l] at le
  refine Rat.le_trans (Prune.Path.compare_sum _ _ _ ?_) le
  intro v _
  apply Prune.Path.compare_sum
  intro d m
  have ok := (l.valid v d m).1
  simp [weightOf,out,ok,Rat.le_refl]

end

end Orienteering.Growth.Param
