import Orienteering.LandmarkCutoff
import Orienteering.JointList
import Orienteering.JointMixed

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


def pieces (I : Instance V) (κ : Rat) : Nat → List (Trip V) → List (Trip V)
  | 0, ts => ts
  | n+1, ts =>
    if κ ≤ total (metric I) (arcs ts) then
      let t := chop I κ ts
      t.1 ++ pieces I κ n t.2
    else ts

omit [DecidableEq V] in
theorem joined_arcs (a c : List (Trip V)) : arcs (a ++ c) = arcs a ++ arcs c := by
  simp [arcs]

omit [DecidableEq V] in
theorem cost_part (I : Instance V) (m : q ∈ ts) :
    total (metric I) q.arcs ≤ total (metric I) (arcs ts) := by
  induction ts with
  | nil => simp at m
  | cons z ts ih =>
    change _ ≤ total (metric I) (z.arcs ++ arcs ts)
    rw [total_append]
    rcases List.mem_cons.mp m with eq | m
    · subst z
      have nn := delta_nn I (arcs ts)
      grind
    have nn := delta_nn I z.arcs
    have le := ih m
    grind

structure Split (I : Instance V) (Z : Zone V) (anc : List V) (D κ : Rat)
    (ts us : List (Trip V)) : Prop where
  good : Rings Z anc us
  cover : arcs ts ⊆ arcs us
  each : ∀ q ∈ us, total (metric I) q.arcs ≤ κ+2*D
  length : 2000*total (metric I) (arcs us) ≤ 2001*total (metric I) (arcs ts)

omit [DecidableEq V] in
theorem no_split (g : Rings Z anc ts) (nn : 0 ≤ D)
    (small : total (metric I) (arcs ts) ≤ κ) : Split I Z anc D κ ts ts := by
  refine ⟨g,fun _ m => m,?_,?_⟩
  · intro q m
    have le := cost_part I m
    grind
  have length := delta_nn I (arcs ts)
  grind

omit [DecidableEq V] in
theorem split_spec (diam : Narrow I Z D) (dp : 0 < D) (cap : 10000*D ≤ κ)
    (g : Rings Z anc ts) (fuel : (arcs ts).length ≤ n) :
    Split I Z anc D κ ts (pieces I κ n ts) := by
  induction n generalizing ts with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
    exact no_split g (by grind) (by rw [e,total]; grind)
  | succ n ih =>
    rw [pieces]
    split
    · next large =>
      have p := chop_spec diam g (by grind) large
      have shrink := p.shrink diam (by grind) (by grind)
      obtain ⟨r,s,h,b⟩ := ih p.right (by omega)
      refine ⟨?_,?_,?_,?_⟩
      · intro q m
        exact (List.mem_append.mp m).elim (p.left q) (r q)
      · rw [joined_arcs]
        intro e m
        exact List.mem_append.mpr ((List.mem_append.mp (p.cover m)).imp_right (fun v => s v))
      · intro q m
        exact (List.mem_append.mp m).elim (fun u => Rat.le_trans (cost_part I u) p.hi) (h q)
      rw [joined_arcs,total_append]
      have cost := p.cost
      have lo := p.lo
      grind
    exact no_split g (by grind) (by grind)

end Orienteering.Discount.Landmark
