import Orienteering.LandmarkSubadd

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


/-- A failed prefix is discarded permanently. The stopping rule
only reads the computed benefit, never the comparison slack. -/
def firstGood (I : Instance V) (bs : List (Block V)) (B : Rat) :
    Nat → List (Trip V) → List (Trip V)
  | 0, _ => []
  | n+1, ts =>
    if B ≤ total (metric I) (arcs ts) then
      let p := chop I B ts
      if B ≤ 5000*profit I bs (arcs p.1) then p.1 else firstGood I bs B n p.2
    else if 0 ≤ profit I bs (arcs ts) then ts else []

structure Short (I : Instance V) (Z : Zone V) (pins : List V) (bs : List (Block V))
    (D B δ : Rat) (ts : List (Trip V)) : Prop where
  legal : Rings Z pins ts
  bounded : total (metric I) (arcs ts) ≤ B+2*D
  positive : 0 ≤ profit I bs (arcs ts)
  gain : B ≤ 5000*(profit I bs (arcs ts) + δ)

omit [DecidableEq V] in
theorem empty_short (I : Instance V) (Z : Zone V) (pins : List V) (bs : List (Block V))
    (pos : 0 < B) (nn : 0 ≤ D) (room : B ≤ 5000*δ) : Short I Z pins bs D B δ [] := by
  refine ⟨by simp [Rings],?_,?_,?_⟩
  · change (0:Rat) ≤ B+2*D
    grind
  · change 0 ≤ profit I bs []
    rw [profit_zero]; exact Rat.le_refl
  change B ≤ 5000*(profit I bs [] + δ)
  rw [profit_zero,Rat.zero_add]; exact room

omit [DecidableEq V] in
theorem short_spec (h : Narrow I Z D) (nn : 0 ≤ D) (pos : 0 < B)
    (big : 10000*D ≤ B) (d : 0 ≤ δ) (good : Rings Z pins ts)
    (long : 10000000*B + total (metric I) (arcs ts) ≤
      1000*(profit I bs (arcs ts) + δ)) (cap : (arcs ts).length ≤ n) :
    Short I Z pins bs D B δ (firstGood I bs B n ts) := by
  have length := delta_nn I (arcs ts)
  induction n generalizing ts with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero cap)
    rw [empty,total,profit_zero] at long
    exact empty_short _ _ _ _ pos nn (by grind)
  | succ n ih =>
    rw [firstGood]
    split
    · next over =>
      have z := chop_spec h good pos over
      dsimp only
      split
      · next yes => exact ⟨z.left,z.hi,by grind,by grind⟩
      next low =>
        have small := z.shrink h nn (by grind)
        have gain := z.preserves nn big (Rat.le_of_lt (Rat.not_le.mp low)) long
        exact ih z.right gain (by omega) (delta_nn I _)
    next under =>
      split
      · next yes => exact ⟨good,by grind,yes,by grind⟩
      exact empty_short _ _ _ _ pos nn (by grind)

end Orienteering.Discount.Landmark
