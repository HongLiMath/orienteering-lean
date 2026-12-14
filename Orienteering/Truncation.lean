import Orienteering.GridCount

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

variable {n : Nat} {C : Region V} {a : V} {i j : Nat}


/-- The smallest block of H containing the comparison set. No
membership test for the comparison set is used by the algorithm. -/
structure Truncation (H : Region V → Prop) (X B : Region V) : Prop where
  block : H B
  sub : Prune.Sub X B
  least : ∀ D, H D → Prune.Sub X D → Prune.Sub B D

section
omit [DecidableEq V]

theorem truncate_exists (I : Instance V) (whole : H full) (touch : X x)
    (blocks : ∀ D, H D → T.block D) : ∃ B, Truncation H X B := by
  suffices aux : ∀ n B, H B → Prune.Sub X B → number I.vertices B ≤ n →
      ∃ C, Truncation H X C from aux _ full whole (fun _ _ => trivial) (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B b sub le
    by_cases better : ∃ C, H C ∧ Prune.Sub X C ∧ ¬ Prune.Sub B C
    · obtain ⟨C,c,xc,no⟩ := better
      have cb : Prune.Sub C B := by
        rcases T.nested (blocks _ c) (blocks _ b) with ok | bad | apart
        · exact ok
        · exact (no bad).elim
        exact (apart (xc touch) (sub touch)).elim
      have witness : ∃ v, B v ∧ ¬ C v :=
        Classical.byContradiction fun fail => no fun v bv =>
          Classical.byContradiction fun cv => fail ⟨v,bv,cv⟩
      obtain ⟨v,bv,cv⟩ := witness
      have lt := number_strict I.vertices cb (I.complete v) bv cv
      exact ih _ (show number I.vertices C < n by omega) C c xc (Nat.le_refl _)
    exact ⟨B,b,sub,fun D d e => Classical.byContradiction fun no => better ⟨D,d,e,no⟩⟩

theorem Truncation.unique (a : Truncation H X B) (b : Truncation H X C) : B = C :=
  funext fun _ => propext ⟨fun t => a.least _ b.block b.sub t,fun t => b.least _ a.block a.sub t⟩

end

theorem truncations (h : History I A l fs s) (g : History I A r gs q) (whole : joint fs s gs q full)
    (touch : X x) :
    ∃ L R B, Truncation (Block fs s) X L ∧ Truncation (Block gs q) X R ∧
      Truncation (joint fs s gs q) X B ∧ Prune.Sub L B ∧ Prune.Sub R B ∧
      ∃ p ∈ commonList I fs s gs q, B = accepts p := by
  obtain ⟨L,left⟩ := truncate_exists I whole.1 touch (T := h.hierarchy) (fun _ t => t)
  obtain ⟨R,right⟩ := truncate_exists I whole.2 touch (T := g.hierarchy) (fun _ t => t)
  obtain ⟨B,b⟩ := truncate_exists I whole touch (T := h.hierarchy) (fun _ t => t.1)
  exact ⟨L,R,B,left,right,b,left.least _ b.block.1 b.sub,right.least _ b.block.2 b.sub,
    (commonList_ok h g _).mp b.block⟩

def surrounds (X : Region V) := weightOf (fun D => Prune.Sub X D)

theorem common_total (k : Ledger I A l fs s us) (X : Region V) :
    prices fs (surrounds X) = total (common X) (I.vertices.flatMap us) := by
  rw [← k.measure]
  apply congr_total
  intro d _
  unfold surrounds weightOf common
  split <;> grind

theorem common_le (t : Rat) (pos : 0 ≤ t) (b : State V) (fx : F x) (xx : X x) :
    period b t (surrounds X) ≤ period b t (met F) := by
  apply Prune.Path.compare_sum
  intro v _
  have nn : 0 ≤ b.increase t v := by unfold State.increase; split <;> grind
  apply Rat.mul_le_mul_of_nonneg_right _ nn
  unfold surrounds weightOf met
  split
  · next sub =>
    rw [if_pos (show hits F (b.cell v) from ⟨x,fx,sub xx⟩)]
    exact Rat.le_refl
  split <;> grind

theorem common_none (t : Rat) (no : ¬ Prune.Sub X (b.cell x)) (xx : X x) :
    period b t (surrounds X) = 0 := by
  refine Eq.trans (congr_total _ ?_) (sum_zero _)
  intro v _
  have miss : ¬ Prune.Sub X (b.cell v) := fun sub =>
    no fun _ u => Eq.trans (sub u) (Eq.symm (sub xx))
  rw [surrounds,weightOf,if_neg miss,Rat.zero_mul]

end

end Orienteering.Growth.Param
