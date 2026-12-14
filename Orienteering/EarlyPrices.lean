import Orienteering.BatchRouting

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}


def Divides (s : Growth.State V) (b : Block V) :=
  ∃ x y, s.rep x = s.rep y ∧ b.mask x ≠ b.mask y

theorem not_split {n : Nat} (m : b ∈ increments (simulate I s n).periods) : ¬ Divides s b := by
  rintro ⟨u,v,eq,neq⟩
  induction n generalizing s with
  | zero => simp [simulate,increments] at m
  | succ n ih =>
    rw [simulate] at m
    split at m
    · contradiction
    next o e =>
      simp only [increments,List.flatMap_cons,List.mem_append] at m
      rcases m with now | later
      · obtain ⟨r,_,rfl⟩ := List.mem_map.mp now
        simp [piece,eq] at neq
      exact ih later (coarser I s o eq)

open Classical in
noncomputable def chargedAt (F : Block V → Prop) (x : V) (b : Block V) :=
  if F b ∧ b.mask x then b.weight else 0

theorem period_bound (h : Sound I A s) {t : Rat} (pos : 0 ≤ t)
    (F : Block V → Prop) (x : V) :
    total (chargedAt F x) (s.roots.map (piece s t)) ≤ t := by
  have bound (r : V) : (piece s t r).weight ≤ t := by
    simp only [piece,nonnegative,Growth.State.increase]
    split <;> grind
  have unit := single_sum h.nodup (s.rep x) (fun _ => t)
  rw [if_pos (h.listed x)] at unit
  refine Rat.le_trans (b := total (fun r => if r = s.rep x then t else 0) s.roots)
    ?_ (by rw [unit]; exact Rat.le_refl)
  have aux (vs : List V) : total (chargedAt F x) (vs.map (piece s t)) =
      total (fun r => chargedAt F x (piece s t r)) vs := by
    induction vs with
    | nil => rfl
    | cons r vs ih => rw [List.map_cons,total,total,ih]
  rw [aux]
  apply Prune.Path.compare_sum
  intro r m
  unfold chargedAt
  split
  · next a =>
    have eq : s.rep x = s.rep r := of_decide_eq_true a.2
    rw [h.root r m] at eq
    rw [if_pos eq.symm]
    exact bound r
  split <;> grind

theorem early_bound {n : Nat} {t : Rat} {F : Block V → Prop} (h : Sound I A s) (pos : 0 ≤ t)
    (early : ∀ b ∈ increments (simulate I s n).periods, F b → Divides (probe I s t n) b) (x : V) :
    total (chargedAt F x) (increments (simulate I s n).periods) ≤ t := by
  induction n generalizing s t with
  | zero => exact pos
  | succ n ih =>
    cases e : next I s with
    | none => simpa only [simulate,e,increments,List.flatMap_nil,total] using pos
    | some o =>
      by_cases le : o.1 ≤ t
      · simp only [probe,simulate,e,if_pos le,increments,List.flatMap_cons] at early ⊢
        have recu := ih (h.step e) (show 0 ≤ t-o.1 by grind)
          (fun b m => early b (List.mem_append.mpr (.inr m)))
        have first := period_bound h (delay h e) F x
        rw [total_append]
        unfold increments at recu
        grind
      have no (b : Block V) (m : b ∈ increments (simulate I s (n+1)).periods) :
          chargedAt F x b = 0 := by
        unfold chargedAt
        split
        · next k =>
          have d := early b m k.1
          simp only [probe,e,if_neg le] at d
          exact False.elim (not_split m d)
        rfl
      rw [congr_total _ no,Prune.sum_zero]
      exact pos

end Orienteering.Discount
