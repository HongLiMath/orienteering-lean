import Orienteering.LandmarkSnip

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


def chop (I : Instance V) (B : Rat) : List (Trip V) → Result V
  | [] => ([],[])
  | q::ts =>
    if B ≤ total (metric I) q.arcs then snip q ts (slice I B q.src q.arcs)
    else
      let out := chop I (B-total (metric I) q.arcs) ts
      (q::out.1,out.2)

omit [DecidableEq V] in
theorem chop_prepend (good : Rings Z pins (q::ts))
    (step : Chopped I Z pins D (B-total (metric I) q.arcs) ts out) :
    Chopped I Z pins D B (q::ts) (q::out.1,out.2) := by
  obtain ⟨l,r,sub,c,n,lo,hi,pay⟩ := step
  constructor
  · intro t m
    rcases List.mem_cons.mp m with rfl | k
    · exact good _ (.head _)
    exact l t k
  · exact r
  · change q.arcs ++ arcs ts ⊆ (q.arcs ++ arcs out.1) ++ arcs out.2
    rw [List.append_assoc]
    intro e m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun k => sub k))
  · simp only [List.length_cons]; omega
  · change (q.arcs ++ arcs out.1).length + (arcs out.2).length ≤ (q.arcs ++ arcs ts).length + 2
    rw [List.length_append,List.length_append]
    omega
  · change B ≤ total (metric I) (q.arcs ++ arcs out.1)
    rw [total_append]; grind
  · change total (metric I) (q.arcs ++ arcs out.1) ≤ _
    rw [total_append]; grind
  change total (metric I) (q.arcs ++ arcs out.1) + total (metric I) (arcs out.2) ≤
    total (metric I) (q.arcs ++ arcs ts) + 2*D
  rw [total_append,total_append]; grind

omit [DecidableEq V] in
theorem chop_spec (h : Narrow I Z D) (good : Rings Z pins ts)
    (pos : 0 < B) (le : B ≤ total (metric I) (arcs ts)) :
    Chopped I Z pins D B ts (chop I B ts) := by
  induction ts generalizing B with
  | nil => exact False.elim (Rat.not_le.mpr pos le)
  | cons q ts ih =>
    rw [chop]
    split
    · next yes =>
      have pair := good q (.head _)
      exact snip_spec h good (sliced h pair.2.2.2.1 pair.2.2.2.2 pos yes)
    next no =>
      change B ≤ total (metric I) (q.arcs ++ arcs ts) at le
      rw [total_append] at le
      exact chop_prepend good (ih (fun _ m => good _ (.tail _ m)) (by grind) (by grind))

omit [DecidableEq V] in
theorem Chopped.shrink (z : Chopped I Z pins D B ts out) (h : Narrow I Z D)
    (nn : 0 ≤ D) (large : 2*D < B) : (arcs out.2).length < (arcs ts).length := by
  have bound := narrow_length h (rings_legal z.left)
  have lo := z.lo
  have min : 2 < (arcs out.1).length := by
    apply Nat.lt_of_not_le
    intro bad
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bad) nn
    grind
  have size := z.size
  omega

end Orienteering.Discount.Landmark
