import Orienteering.LandmarkBand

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

variable {w size : Rat} {points : List V}
open Prune.Path (steps)


theorem positions (fixed : A u) (first : u ∈ pins) (sites : Net I u w points) :
    Reserve.Sites I (Loops.marks A pins) (ball I u w) (100*w) w w w points := by
  constructor
  · intro x y h close
    have d : I.d u x ≤ w := of_decide_eq_true h
    have := I.nonneg u x
    have := I.triangle u x y
    exact sites y (by grind)
  intro x h
  exact ⟨u,by simp [Loops.marks,first,fixed],of_decide_eq_true h⟩

omit [DecidableEq V] in
theorem space (I : Instance V) (u : V) (pos : 0 < w) :
    Loops.Neighborhood I (ball I u w) w (210*w) (accepts (band I u w).allowed) := by
  intro x v hx close
  have d : I.d u x ≤ w := of_decide_eq_true hx
  have := I.triangle u x v
  change decide (I.d u v ≤ 250*w) = true
  exact decide_eq_true (by grind)

omit [DecidableEq V] in
theorem local_mark (h : Central I u w es) (Z : Zone V) :
    Reserve.Marked [jobOf Z] (fun _ => es) (ball I u w) := by
  intro _ _ e m
  exact ⟨decide_eq_true (h e m).1,decide_eq_true (h e m).2⟩

theorem make_stock (fixed : A u) (first : u ∈ pins) (pos : 0 ≤ lam)
    (wp : 0 < w) (h : Central I u w es) (sites : Net I u w points)
    (many : Batch.Many I (run I A lam).periods [jobOf Z] (fun _ => es) pins (2*(100*w))
      (points.length*points.length + 2*n)) :
    ∃ ts ∈ Loops.catalogAt I A lam (100*w) (ball I u w) n, ts.length = n ∧
      Loops.Supply I A (run I A lam).periods pins (accepts (band I u w).allowed)
        u (210*w) (90*((n:Rat)*w)) 0 ts := by
  have merged := central_merge fixed h pos wp
  have nn : 0 ≤ (n:Rat)*w := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt wp)
  exact Loops.many_supply fixed pos (Rat.le_of_lt wp) (by grind)
    (positions fixed first sites) (fun _ _ => merged) (local_mark h Z)
    many (by grind) (by grind) (space I u wp) (by grind)

end Orienteering.Discount.Landmark
