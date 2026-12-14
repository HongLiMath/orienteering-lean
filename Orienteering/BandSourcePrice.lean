import Orienteering.BandCover

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Classical

theorem per_block (hist : History (focused I x M) (mark x y x y (requests x y qs)) lam fs s)
    (cover : Covers (focused I x M) (mark x y x y (requests x y qs)) (arcs ts) vs) (mem : b ∈ increments fs) (xs : List V) :
    let ds := requests x y qs
    let ok := current (focused I x M) M x y ds b
    2*(met (vertices x y xs) (accepts b.mask)*b.weight) +
      (if ok then (if touches b (arcs ts) then 2*b.weight else 0) else 0) ≤
      2*(met (members vs) (accepts b.mask)*b.weight) +
      2*(unit (arcs ts) vs (accepts b.mask)*b.weight) +
      (if ok then b.weight * Batch.capTwo (Discount.load b (steps x y xs)) else 0) := by
  intro ds ok
  by_cases yes : ok
  · have no := eligible_off yes
    have last : mark x y x y ds y := by simp [mark]
    rw [if_pos yes,if_pos yes]
    exact covered_block _ ts x y xs (fun m => no x m (mark_start ..)) (fun m => no y m last)
  rw [if_neg yes,if_neg yes]
  have nn := b.pos
  by_cases pos : 0 < b.weight
  · have pin : ∃ z, b.mask z ∧ mark x y x y ds z := by
      apply Classical.byContradiction
      intro h
      exact yes (admitted hist mem pos (fun z m k => h ⟨z,m,k⟩))
    obtain ⟨z,m,f⟩ := pin
    have per := Rat.mul_le_mul_of_nonneg_right (cover.charge f m) nn
    rw [Rat.add_mul,Rat.one_mul] at per
    have le : met (vertices x y xs) (accepts b.mask)*b.weight ≤ b.weight := by
      unfold met; split <;> grind
    dsimp only [ds] at *
    grind
  have z : b.weight = 0 := by grind
  simp only [z,Rat.mul_zero,Rat.add_zero,Rat.le_refl]

theorem pool_eq (J : Instance V) (M : V → Bool) (x y : V) (ds : List (V × V))
    (fs : List (Frame V)) :
    Zone.pool J (zoneOf M (mark x y x y ds)) fs ds =
      (increments fs).filter (current J M x y ds) := by
  rw [Zone.pool,eligible,List.filter_filter]
  rfl

/-- Discounts disallowed at sinks can be paid by the virtual edges.
Only the chosen representatives remain after charging the forest. -/
theorem source_price (hist : History (focused I x M) (mark x y x y (requests x y qs)) lam fs s)
    (cover : Covers (focused I x M) (mark x y x y (requests x y qs)) (arcs ts) vs) (xs : List V) :
    let ds := requests x y qs
    let J := focused I x M
    let Z := zoneOf M (mark x y x y ds)
    reference J Z fs ds x y xs + 2*prices fs (met (vertices x y xs)) +
      rebate (Zone.pool J Z fs ds) ts ≤ length J x y xs +
      2*prices fs (met (members vs)) + 2*prices fs (unit (arcs ts) vs) := by
  intro ds J Z
  have h := compare_sum _ _ (increments fs) (fun b mem => per_block hist cover mem xs)
  rw [add_sum,add_sum,add_sum,total_scale,total_scale,total_scale,
    price_table hist,price_table hist,price_table hist] at h
  have len : total (metric J) (steps x y xs) = length J x y xs := steps_length J x y xs
  unfold reference objective rebate
  rw [len]
  unfold Z
  rw [pool_eq,Batch.sum_filter,Batch.sum_filter]
  simp only [Rat.mul_one]
  dsimp only [Batch.capTwo,ds,J] at h ⊢
  grind

end Whole

end Orienteering.Discount.Carve.Band.Boundary
