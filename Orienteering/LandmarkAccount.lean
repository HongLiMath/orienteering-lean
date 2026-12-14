import Orienteering.LandmarkBalance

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


def Settings.frames (r : Settings V) (I : Instance V) := (run I r.fixed r.price).periods

def levy (I : Instance V) (r : Settings V) (qs : Pairs V) (k : Nat) (t : Rat) :=
  2*(((k+1:Nat):Rat)*t) + (qs.length:Rat)*r.error I

def insideCost (I : Instance V) (r : Settings V) (es : Pairs V) :=
  objective (metric I) (increments (r.frames I)) 1 es

def Few (I : Instance V) (r : Settings V) (pins : List V) (u : V) (es : Pairs V)
    (k : Nat) (t : Rat) :=
  Batch.missed I (r.frames I) [jobOf r.zone] (fun _ => es) ≤
    bonus pins u (increments (r.frames I)) + 2*(((k+1:Nat):Rat)*t)

theorem few_cost (f : Few I r pins u es k t) (qs : Pairs V) :
    slack I r [] qs es ≤ insideCost I r es +
      bonus pins u (increments (r.frames I)) + levy I r qs k t := by
  have h := Rat.le_trans (single_loss I _ _ es) (Rat.add_le_add_left.mpr f)
  rw [slack,no_use]
  change objective _ (table I r.zone (r.frames I)) _ es + _ ≤ _
  unfold insideCost levy
  grind

theorem inside_pos (pos : 0 ≤ r.price) (es : Pairs V) : 0 ≤ insideCost I r es := by
  apply nonnegative
  rintro ⟨a,b⟩
  have h := (record I r.fixed pos).1
  unfold residual metric Settings.frames
  rw [incremental_price h]
  have := h.feasible a b
  dsimp only
  grind

omit [DecidableEq V] in
theorem delta_nn (I : Instance V) (qs : Pairs V) : 0 ≤ total (metric I) qs :=
  total_nonneg _ (fun _ _ => I.nonneg ..)

omit [DecidableEq V] in
include ok in
theorem levy_est (tp : 0 ≤ t) (qs : Pairs V) (k : Nat) :
    0 ≤ levy I r qs k t ∧ direct I r qs ≤ total (metric I) qs + levy I r qs k t := by
  have non : 0 ≤ ((k+1:Nat):Rat)*t := Rat.mul_nonneg Rat.natCast_nonneg tp
  have err : 0 ≤ (qs.length:Rat)*r.error I := Rat.mul_nonneg Rat.natCast_nonneg (error_nn ok)
  unfold levy direct; grind

theorem to_single (r : Settings V) (I : Instance V) (u v : V) (ys : List V)
    (h : Rings Z (route u v ys) (build I r u v ys).2) :
    Rings Z [u] (build I r u v ys).2 :=
  single_root (ts := scan I (mark r (route u v ys)) false [] (requests u v ys)) (v := v) h

end Orienteering.Discount.Landmark
