import Orienteering.SplitLoss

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


section
omit [DecidableEq V]

theorem shared_sum (H : Region V → Prop) (us : V → List (Atom V)) (I : Instance V)
    (g : Atom V → Rat) (ok : ∀ d, 0 ≤ g d) :
    total (fun v => total g (sharedRows H us v)) I.vertices ≤
      total (fun v => total g (us v)) I.vertices := by
  apply Prune.Path.compare_sum
  intro v _
  unfold sharedRows
  induction us v with
  | nil => exact Rat.le_refl
  | cons d ds ih =>
    rw [total,List.filter_cons]
    have := ok d
    split <;> (try rw [total]) <;> grind

theorem shared_price (H : Region V → Prop) (us : V → List (Atom V)) (I : Instance V)
    (X : Region V) : priceOn I (sharedRows H us) X ≤ priceOn I us X := by
  apply shared_sum
  intro d; rw [paid]; split
  · exact d.nonneg
  exact Rat.le_refl

theorem shared_chain (H : Region V → Prop) (us : V → List (Atom V)) (I : Instance V)
    (S : Region V) (v : V) :
    chainPrice I (sharedRows H us) S v ≤ chainPrice I us S v := by
  apply shared_sum
  intro d; rw [chainPay]; split
  · exact d.nonneg
  exact Rat.le_refl

theorem share_cost (whole : H full) (loss : total (measured (lost H) us) I.vertices ≤ ε)
    (F : Region V) : priceOn I us F ≤ priceOn I (sharedRows H us) F + ε := by
  have upper : priceOn I us F ≤ priceOn I (sharedRows H us) F +
      total (measured (lost H) us) I.vertices := by
    unfold priceOn
    rw [← Prune.Path.add_sum]
    apply Prune.Path.compare_sum
    intro v _
    unfold sharedRows measured
    induction us v with
    | nil => simp [total]; grind
    | cons d ds ih =>
      have pos := d.nonneg
      simp only [total,List.filter_cons,
        decide_eq_true_eq]
      by_cases hit : H d.cell
      · have no : ¬ lost H d.cell := fun p => p.1 hit
        rw [if_pos hit,total,weightOf,if_neg no]; grind
      have yes : lost H d.cell := ⟨hit,fun eq => hit (eq.symm ▸ whole)⟩
      rw [if_neg hit,weightOf,if_pos yes,paid]
      split <;> grind
  grind

end

end

end Orienteering.Growth.Param
