import Orienteering.LandmarkCutoff
import Orienteering.SeriesOrder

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


/-- Each trip is considered once. Postpone it if its marginal profit is negative.
This order works for all lower bounds simultaneously. -/
def arrange (I : Instance V) (bs : List (Block V)) : Pairs V → List (Trip V) → List (Trip V)
  | _, [] => []
  | H, z::ts =>
    if profit I bs H ≤ profit I bs (H ++ z.arcs) then
      z::arrange I bs (H ++ z.arcs) ts
    else arrange I bs H ts ++ [z]

omit [DecidableEq V] in
theorem arranged (I : Instance V) (bs : List (Block V)) (H : Pairs V) (ts : List (Trip V)) :
    (arrange I bs H ts).Perm ts := by
  induction ts generalizing H with
  | nil => exact .nil
  | cons z ts ih =>
    rw [arrange]
    split
    · exact .cons _ (ih _)
    exact List.perm_append_comm.trans (.cons _ (ih _))

omit [DecidableEq V] in
theorem decreasing (I : Instance V) (bs : List (Block V)) (sub : H ⊆ K) (es : Pairs V) :
    profit I bs (K ++ es) - profit I bs K ≤ profit I bs (H ++ es) - profit I bs H := by
  have le : earned (available bs K) es ≤ earned (available bs H) es := by
    unfold earned available
    rw [Batch.sum_filter,Batch.sum_filter]
    apply Prune.Path.compare_sum
    intro b _
    have h (v : touches b H) : touches b K := by
      obtain ⟨e,m,t⟩ := List.any_eq_true.mp v
      exact List.any_eq_true.mpr ⟨e,sub m,t⟩
    have := b.pos
    split <;> split <;> try split
    all_goals grind
  rw [profit_add,profit_add,expense,expense]
  grind

omit [DecidableEq V] in
theorem safe_arrange (start : τ ≤ profit I bs H)
    (finish : τ ≤ profit I bs (H ++ arcs ts)) :
    Loops.Safe (profit I bs) τ H (arrange I bs H ts) := by
  induction ts generalizing H with
  | nil => exact .stop start
  | cons z ts ih =>
    have eq : H ++ arcs (z::ts) = (H ++ z.arcs) ++ arcs ts := by
      simp only [arcs,List.flatMap_cons,List.append_assoc]
    rw [eq] at finish
    rw [arrange]
    split
    · next yes => exact .add start (ih (Rat.le_trans start yes) finish)
    next no =>
      have p : ((H ++ z.arcs) ++ arcs ts).Perm ((H ++ arcs ts) ++ z.arcs) := by
        simp only [List.append_assoc]
        exact List.perm_append_comm.append_left _
      rw [profit_perm I bs p] at finish
      have loss := decreasing I bs (K := H ++ arcs ts) (H := H)
        (fun _ m => List.mem_append.mpr (.inl m)) z.arcs
      have ok : τ ≤ profit I bs (H ++ arcs ts) := by grind
      have w := ((Loops.arcs_perm (arranged I bs H ts)).append_left H).append_right z.arcs
      exact (ih start ok).last z (by rw [profit_perm I bs w]; exact finish)

end Orienteering.Discount.Landmark
