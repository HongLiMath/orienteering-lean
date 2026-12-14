import Orienteering.LandmarkReserve
import Orienteering.LandmarkGreedy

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

variable {B δ κ τ : Rat} {q : Trip V} {z₀ : V} {a c : List (Trip V)}

variable {w : Rat} {f : Proposal V} {rows : V → List (Prune.Atom V)}
open Prune.Path (steps)

open Growth.Completion.Restricted
variable {anc anc' : List V} {φ : Pairs V → Rat}


/-- The second group may still earn credit for a block met by the
first group if this block contains an anchor of the first group. -/
def unpaid (fs : List (Frame V)) (anc : List V) (H : Pairs V) (anc' : List V) :=
  (clear anc' (increments fs)).filter fun b => !(touches b H && !pin anc b)

theorem unpaid_sum (fs : List (Frame V)) (anc anc' : List V) (H K : Pairs V) :
    earned (clear anc (increments fs)) H + earned (unpaid fs anc H anc') K =
    2 * total (fun b => Joint.amount (Joint.either H anc K anc') (accepts b.mask) * b.weight)
      (increments fs) := by
  rw [clear_sum,unpaid,earned,Batch.sum_filter,clear,Batch.sum_filter,
      ← total_scale,← total_scale,← Prune.Path.add_sum]
  apply congr_total
  intro b _
  have t := touch_iff (b := b) (H := H)
  have u := touch_iff (b := b) (H := K)
  have p := pin_iff (b := b) (pins := anc)
  have q := pin_iff (b := b) (pins := anc')
  simp only [unit,Joint.amount,Joint.either,credit,← t,← u,← p,← q]
  cases touches b H <;> cases touches b K <;> cases pin anc b <;> cases pin anc' b <;>
    simp <;> grind

theorem account (hist : History I A lam fs s) (anc anc' : List V) (H K : Pairs V) :
    Loops.saving I fs anc H + profit I (unpaid fs anc H anc') K =
      4*prices fs (Joint.amount (Joint.either H anc K anc')) -
        total (metric I) (H ++ K) := by
  have h := unpaid_sum fs anc anc' H K
  rw [clear_sum,price_table hist,price_table hist] at h
  rw [Loops.saving,profit,total_append]
  grind

theorem second_gain (hist : History I A lam fs s) (anc anc' : List V) (H K : Pairs V) :
    Loops.saving I fs anc' K - total (metric I) H ≤
      Loops.saving I fs anc H + profit I (unpaid fs anc H anc') K := by
  have le : prices fs (unit K anc') ≤ prices fs (Joint.amount (Joint.either H anc K anc')) := by
    rw [← price_table hist,← price_table hist]
    apply Prune.Path.compare_sum
    intro b _
    apply Rat.mul_le_mul_of_nonneg_right _ b.pos
    simp only [unit,Joint.amount,Joint.either]
    split <;> split <;> grind
  rw [account hist,Loops.saving,total_append]
  grind

end Orienteering.Discount.Landmark
