import Orienteering.BandWholeTable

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

open Refine Poly

theorem at_le (I : Instance V) (x y : V) (M : V → Bool) (h : Nat) (ds : List (V × V))
    (pos : 0 ≤ l) : (atPrice I x y M h ds l).length ≤ perPrice I.vertices.length :=
  packet_size I y M (mark_start x y x y ds) _ pos

theorem series_le (I : Instance V) (x y : V) (M : V → Bool) (h m : Nat)
    (ds : List (V × V)) :
    (series I x y M h m ds).length ≤
      Precision.limitCount I.vertices.length (m+1) * perPrice I.vertices.length := by
  let J := focused I x M
  let B := mark x y x y ds
  have size : (rates J B x m).length ≤ Precision.limitCount I.vertices.length (m+1) :=
    by apply Precision.limit_count
  unfold series
  dsimp only
  split
  · refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ size)
    exact fun _ mem => at_le I x y M h ds (nonneg_rates J B x mem)
  exact Nat.zero_le _

def rowsBound (k n : Nat) :=
  Refine.listBound (n*n) k * (Precision.limitCount n (ticks n+1) * perPrice n)

def added (I : Instance V) (x y : V) (R : Rat) (k : Nat) :=
  let m := ticks I.vertices.length
  (table I x y (disk I x (beta R)) (m+1) m k).map (tidy x y)

def schedule (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  added I x y R k ++ Boundary.schedule I a R x y k

def bound (k n : Nat) := rowsBound k n + Boundary.bound k n

theorem bound_poly (k : Nat) : Poly (bound k) := by
  have n := Poly.input
  have cap := Precision.limit_poly (ticks_poly.plus (Poly.constant 1))
  have e : Poly perPrice := (((Poly.constant 3).times n).times n).plus (Poly.constant 1)
  exact ((Refine.list_poly (n.times n) k).times (cap.times e)).plus (Boundary.bound_poly k)

theorem schedule_le (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    (schedule I a R x y k).length ≤ bound k I.vertices.length := by
  rw [schedule,List.length_append,added,List.length_map]
  refine Nat.add_le_add ?_ (Boundary.schedule_le I a R x y k)
  exact Nat.le_trans (flat_size (fun ds _ => series_le I x y _ _ _ ds))
    (Nat.mul_le_mul_right _ (demand_count I x y k))

theorem schedule_short (mem : xs ∈ schedule I a R x y k) : xs.length ≤ I.vertices.length := by
  rcases List.mem_append.mp mem with w|v
  · obtain ⟨us,_,rfl⟩ := List.mem_map.mp w
    exact nodup_bound _ _ (tidy_proper x y us).1 (fun {_} _ => I.complete _)
  exact Boundary.schedule_short v

end Whole

end Orienteering.Discount.Carve.Band.Boundary
