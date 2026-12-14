import Orienteering.CutRefined
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim


theorem prices_le_on {k : Region V → Rat} (h : History I A lam fs s)
    (le : ∀ D, Block fs s D → g D ≤ k D) : prices fs g ≤ prices fs k := by
  obtain ⟨rows,lg⟩ := h.ledger
  rw [← lg.measure,← lg.measure]
  apply sum_le
  intro a m
  obtain ⟨v,_,r⟩ := List.mem_flatMap.mp m
  exact Rat.mul_le_mul_of_nonneg_right (le _ (lg.valid v a r).1) a.nonneg

theorem edge_split (h : History I A lam fs s) (a : A x = true) (b : A y = true)
    (Q : Region V) (nv : coordinate fs x y v ≠ meetTime fs x y)
    (nw : coordinate fs x y w ≠ meetTime fs x y) :
    prices fs (across v w) ≤ sepDist fs x y v w + prices fs (free Q v w) +
      prices fs (early Q x y v) + prices fs (early Q x y w) := by
  unfold sepDist
  rw [← prices_add,← prices_add,← prices_add]
  apply prices_le_on h
  intro D block
  have late : D x → D y → D v ∧ D w :=
    fun dx dy => ⟨Classical.byContradiction (fun n => nv (center_if_omitted h a b block dx dy n)),
      Classical.byContradiction (fun n => nw (center_if_omitted h a b block dx dy n))⟩
  have m := (separates_bounds x y v w D).1
  have n := (across_bounds v w D).1
  by_cases touch : meets Q D
  · by_cases sep : D x ↔ D y
    · by_cases dx : D x
      · obtain ⟨dv,dw⟩ := late dx (sep.mp dx)
        simp [early,separates,free,dx,sep.mp dx,touch,across,indicator,dv,dw,Rat.add_zero,Rat.le_refl]
      have dy : ¬D y := mt sep.mpr dx
      have k := paid_edge Q v w D
      simp only [early,spent,touch,dx,dy,not_false_eq_true,and_self,if_true] at k ⊢
      grind
    have off : ¬ (meets Q D ∧ ¬D x ∧ ¬D y) := by grind
    rw [separates,if_neg sep,early,if_neg off,early,if_neg off,free,if_pos touch]
    grind
  simp only [early,free,touch,false_and,if_false]
  grind

theorem near_charge (h : History I A lam fs s) (a : A x = true) (b : A y = true)
    (k : History (muted I p) A lam gs q)
    (nn : 0 ≤ ρ) (close : near Q I x y ρ) (rs : Residual I Q (sepDist gs x y) fs)
    (v : V) :
    Near (prices gs (across x y)) ρ (coordinate gs x y v) (prices fs (early Q x y v)) := by
  have le : ∀ u v, sepDist gs x y u v ≤ I.d u v := sep_le_dist k x y
  obtain ⟨pos,small,tight⟩ := early_bound h a b nn close rs le v
  by_cases z : prices fs (early Q x y v) = 0
  · exact .inl z
  refine .inr ⟨pos,?_⟩
  have rev : sepDist gs x y y v = coordinate gs y x v := by
    have eq : separates x y y v = separates y x y v := by
      funext D
      unfold separates; split <;> split <;> grind
    rw [coordinate,sepDist,sepDist,eq]
  rcases tight z with m | m
  · change coordinate gs x y v ≤ 2*ρ at m; left; grind
  rw [rev] at m
  have := flip gs x y v
  right; grind

end

end Orienteering.Growth.Cuts
