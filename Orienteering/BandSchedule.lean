import Orienteering.BandSurvey

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
open Refine
variable {m : Nat}

def perPrice (n : Nat) := 3*n*n + 1

def scheduleBound (k m n : Nat) :=
  n*n*(Refine.listBound (n*n) k * (Precision.limitCount n (m+1) * perPrice n))

theorem atRate_le (I : Instance V) (a x y u v : V) (nn : 0 ≤ t)
    (pos : 0 ≤ lam) (h : Nat) (ds : List (V × V)) :
    (atRate I a x y u v t nn h ds lam).length ≤ perPrice I.vertices.length := by
  exact Nat.succ_le_succ (menu_bound I _ x y _ nn _ _ (mark_start ..) pos)

theorem runRates_le (I : Instance V) (a x y u v : V) (nn : 0 ≤ t)
    (h m : Nat) (ds : List (V × V)) :
    (runRates I a x y u v t nn h m ds).length ≤
      Precision.limitCount I.vertices.length (m+1) * perPrice I.vertices.length := by
  let J := common I (I.d a) x [u,v] t nn
  let B := mark x y u v ds
  have eq : J.vertices = I.vertices := (common_profiles ..).1
  have count : (rates J B x m).length ≤ Precision.limitCount I.vertices.length (m+1) := by
    rw [← eq]
    apply Precision.limit_count
  unfold runRates
  dsimp only
  split
  · refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ count)
    exact fun _ mem => atRate_le I a x y u v nn (nonneg_rates J B x mem) h ds
  exact Nat.zero_le _

theorem survey_le (I : Instance V) (a x y : V) (nn : 0 ≤ t) (h m k : Nat) :
    (survey I a x y t nn h m k).length ≤ scheduleBound k m I.vertices.length := by
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq (pairs_size ..)))
  intro e _
  exact Nat.le_trans (flat_size (fun ds _ => runRates_le I a x y e.1 e.2 nn h m ds))
    (Nat.mul_le_mul_right _ (demand_count I e.1 e.2 k))

def ticks (n : Nat) := 16777216*((n+1)*(n+1))
def bound (k n : Nat) := scheduleBound k (ticks n) n

theorem ticks_poly : Poly ticks := (Poly.constant 16777216).times (Poly.succ.times Poly.succ)

theorem bound_poly (k : Nat) : Poly (bound k) := by
  have n := Poly.input
  have cap := Precision.limit_poly (ticks_poly.plus (Poly.constant 1))
  have e : Poly perPrice := (((Poly.constant 3).times n).times n).plus (Poly.constant 1)
  exact (n.times n).times ((Refine.list_poly (n.times n) k).times (cap.times e))

def schedule (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  if pos : 0 < R then
    let m := ticks I.vertices.length
    (survey I a x y (beta R) (beta_small pos).1 (m+1) m k).map (tidy x y)
  else []

theorem schedule_le (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    (schedule I a R x y k).length ≤ bound k I.vertices.length := by
  rw [schedule]
  split
  · rw [List.length_map]; exact survey_le ..
  exact Nat.zero_le _

theorem schedule_short (m : xs ∈ schedule I a R x y k) : xs.length ≤ I.vertices.length := by
  unfold schedule at m
  split at m
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
    exact nodup_bound _ _ (tidy_proper x y w).1 (fun {_} _ => I.complete _)
  contradiction

end Orienteering.Discount.Carve.Band.Boundary
