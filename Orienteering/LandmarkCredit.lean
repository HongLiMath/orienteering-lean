import Orienteering.LandmarkPoly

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


/-- Only blocks missing the chosen anchors can be credited. -/
def clear (pins : List V) (bs : List (Block V)) := bs.filter fun b => !pin pins b

def score (I : Instance V) (fs : List (Frame V)) (pins : List V) (ts : List (Trip V)) :=
  profit I (clear pins (increments fs)) (arcs ts)

omit [DecidableEq V] in
theorem touch_iff :
    touches b H ↔ Prune.hits (onPath H) (accepts b.mask) := by
  refine ⟨Completion.touched,?_⟩
  rintro ⟨w,⟨e,m,rfl | rfl⟩,h⟩
  · exact List.any_eq_true.mpr ⟨e,m,Bool.or_eq_true_iff.mpr (.inl h)⟩
  exact List.any_eq_true.mpr ⟨e,m,Bool.or_eq_true_iff.mpr (.inr h)⟩

omit [DecidableEq V] in
theorem pin_iff : pin pins b ↔ Prune.hits (members pins) (accepts b.mask) :=
  List.any_eq_true

omit [DecidableEq V] in
theorem clear_sum (pins : List V) (bs : List (Block V)) (H : Pairs V) :
    earned (clear pins bs) H =
      2 * total (fun b => unit H pins (accepts b.mask) * b.weight) bs := by
  rw [earned,clear,Batch.sum_filter,← total_scale]
  apply congr_total
  intro b _
  have p := pin_iff (b := b) (pins := pins)
  have t := touch_iff (b := b) (H := H)
  unfold unit credit
  split <;> split <;> grind

theorem score_eq (h : History I A lam fs s) (pins : List V) (ts : List (Trip V)) :
    score I fs pins ts = Loops.saving I fs pins (arcs ts) := by
  rw [score,profit,clear_sum,price_table h,Loops.saving]
  grind

theorem roots (I : Instance V) (h : Rings Z pins ts) (fixed : ∀ z ∈ pins, A z) :
    Rooted I A pins (arcs ts) := by
  induction ts with
  | nil =>
    intro K _ v on
    obtain ⟨_,m,_⟩ := on
    simp [arcs] at m
  | cons q ts ih =>
    obtain ⟨m,_,_,path,_⟩ := h q (.head _)
    exact (Rooted.of_trail I (fixed _ m) m path).join (ih (fun t k => h t (.tail _ k)))

end Orienteering.Discount.Landmark
