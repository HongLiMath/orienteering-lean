import Orienteering.LandmarkRate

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

open Loops.Accuracy (extent)
variable {a : V} {R : Rat} {o : List V} {J : Instance V}


omit [DecidableEq V] in
theorem scale_eq (m n : Nat) : (scale m n:Rat) =
    10000000*(m:Rat) + 1000*(2*((cutoff n+1:Nat):Rat)+2) := by
  rw [scale,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_mul]
  rfl

omit [DecidableEq V] in
theorem enough_scale (nn : 0 ≤ w) (len : points.length ≤ 418) (d : I.d u v ≤ w)
    (cnt : ys.length+1 ≤ Grid.size I)
    (dist : (scale m n:Rat)*w ≤ total (metric I) (requests u v ys))
    (A : V → Bool) (lam : Rat) :
    Enough I (base I A lam u w) u v ys points w ((m:Rat)*w) n := by
  have sz : cut points n + 1 ≤ cutoff n + 1 :=
    Nat.succ_le_succ (Nat.add_le_add_right (Nat.mul_le_mul len len) _)
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr sz) nn
  have toll := rate_bound nn (ys.length+1) cnt A u lam
  rw [scale_eq] at dist
  unfold Enough levy
  dsimp only
  rw [req_count]
  grind

omit [DecidableEq V] in
theorem screen_length (keep : ∀ z ∈ route u v ys, filterAt I x u w points z) :
    total (metric (screen I x u w points)) (requests u v ys) =
      total (metric I) (requests u v ys) := by
  rw [req_steps]
  exact (steps_length (screen I x u w points) u v ys).trans
    ((Loops.focused_length I x u v ys keep).trans (steps_length I u v ys).symm)

theorem segment_size (nd : (route x y o).Nodup) (seg : (route u v xs).Sublist (route x y o)) :
    xs.length + 1 ≤ Grid.size I := by
  have count := nodup_bound (route x y o) I.vertices nd (fun _ _ => I.complete _)
  have le := Nat.le_trans seg.length_le count
  simp only [route,List.length_cons,List.length_append,List.length_nil] at le
  unfold Grid.size
  omega

end Orienteering.Discount.Landmark
