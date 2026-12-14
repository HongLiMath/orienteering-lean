import Orienteering.LandmarkBonus

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {jobs : List (Group V)} {walks : Group V → Pairs V} {cover : List V}


omit [DecidableEq V] in
theorem one_unpaid (s : Growth.State V) (u : V)
    (early : Batch.excludedAt I jobs walks b → Divides s b)
    (hit : Batch.excludedAt I jobs walks b → ¬ pin pins b →
      0 < b.weight → ∃ v ∈ cover, b.mask v) :
    Batch.loss I jobs walks b ≤ extra pins u b +
      2*total (fun v => chargedAt (Divides s) v b) (u::cover) := by
  have nn := extra_nn pins u b
  have free := total_nonneg (u::cover)
    (f := fun v => chargedAt (Divides s) v b) (fun _ _ => Batch.charge_pos ..)
  unfold Batch.loss
  split
  · next exc =>
    by_cases p : 0 < b.weight
    · by_cases paid : pin pins b ∧ ¬ b.mask u
      · rw [extra,if_pos (by simp [paid.1,paid.2])]
        grind
      have mem : ∃ v ∈ u::cover, b.mask v := by
        by_cases yes : b.mask u
        · exact ⟨u,.head _,yes⟩
        obtain ⟨v,m,h⟩ := hit exc (fun k => paid ⟨k,yes⟩) p
        exact ⟨v,.tail _ m,h⟩
      obtain ⟨v,m,h⟩ := mem
      have le := one_le (u::cover) (f := fun w => chargedAt (Divides s) w b)
        (fun _ _ => Batch.charge_pos ..) m
      have eq : chargedAt (Divides s) v b = b.weight := if_pos ⟨early exc,h⟩
      simp only [eq] at le
      grind
    grind
  grind

theorem short_cover (pos : 0 ≤ lam) (tp : 0 ≤ t) (u : V)
    (merged : ∀ j ∈ jobs, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (hit : Batch.Hits (Batch.exceptions I (run I A lam).periods jobs walks pins) cover) :
    let fs := (run I A lam).periods
    Batch.missed I fs jobs walks ≤ bonus pins u (increments fs) +
      2*(((u::cover).length:Rat)*t) := by
  let fs := (run I A lam).periods
  let s := sample I A lam t
  have each (b : Block V) (m : b ∈ increments fs) :
      Batch.loss I jobs walks b ≤ extra pins u b +
        2*total (fun v => chargedAt (Divides s) v b) (u::cover) := by
    apply one_unpaid s u (fun e => Batch.early_merged merged e)
    intro bad off pp
    exact hit b (List.mem_filter.mpr ⟨m,(Bool.and_eq_true ..).mpr
      ⟨(Bool.and_eq_true ..).mpr ⟨bad,by simp [off]⟩,decide_eq_true pp⟩⟩)
  have upper := Prune.Path.compare_sum _ _ (increments fs) each
  rw [Prune.Path.add_sum,total_scale] at upper
  exact Rat.le_trans upper (Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_left (Completion.early_cost I A pos tp (u::cover)) (by decide)))

end Orienteering.Discount.Landmark
