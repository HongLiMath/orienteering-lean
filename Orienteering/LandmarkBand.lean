import Orienteering.LandmarkGain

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


def ball (I : Instance V) (u : V) (w : Rat) := fun y => decide (I.d u y ≤ w)

def band (I : Instance V) (u : V) (w : Rat) : Zone V :=
  ⟨ball I u (250*w),fun _ => true,fun a b => decide (I.d a b < 200*w)⟩

def localize (I : Instance V) (r : Settings V) (u : V) (w : Rat) :=
  {r with zone := band I u w}

def setting (I : Instance V) (r : Settings V) (u : V) (w : Rat) (pins : List V) :=
  mark (localize I r u w) pins

def Central (I : Instance V) (u : V) (w : Rat) (es : Pairs V) :=
  ∀ e ∈ es, I.d u e.1 ≤ w ∧ I.d u e.2 ≤ w

def Net (I : Instance V) (u : V) (w : Rat) (points : List V) :=
  ∀ y, I.d u y ≤ 104*w → ∃ v ∈ points, I.d v y ≤ w

omit [DecidableEq V] in
theorem central_steps (h : ∀ a ∈ route u v xs, I.d z a ≤ w) : Central I z w (steps u v xs) := by
  induction xs generalizing u with
  | nil =>
    intro e m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨h u (.head _),h v (.tail _ (.head _))⟩
  | cons a as ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl | q
    · exact ⟨h u (.head _),h a (.tail _ (.head _))⟩
    exact ih (fun a m => h a (.tail _ m)) _ q

omit [DecidableEq V] in
include ok in
theorem valid_band (u : V) (w : Rat) : Valid I (localize I r u w) x :=
  ⟨ok.fixed,ok.pos,ok.bound,ok.pp⟩

theorem central_margin (r : Settings V) (pins : List V) (h : Central I u w es) (wp : 0 < w) :
    Batch.Margin I [jobOf (setting I r u w pins).zone] (fun _ => es) pins (2*(100*w)) := by
  constructor
  · simp [jobOf]
  · intro j m a off
    obtain rfl := List.mem_singleton.mp m
    simp [jobOf,setting,mark,localize,band,off]
  · intro j m a b small
    obtain rfl := List.mem_singleton.mp m
    change decide (I.d a b < 200*w) = true
    exact decide_eq_true (by grind)
  intro j m e n a side b near
  obtain rfl := List.mem_singleton.mp m
  have bound := h e n
  have tri := I.triangle u a b
  change decide (I.d u b ≤ 250*w) = true
  exact decide_eq_true (by grind)

theorem central_merge (fixed : A u) (h : Central I u w es) (pos : 0 ≤ lam) (wp : 0 < w) :
    ∀ e ∈ es, (sample I A lam w).rep e.1 = (sample I A lam w).rep e.2 := by
  intro e m
  have atTime : Cuts.Together I A w e.1 e.2 :=
    (Cuts.Together.ball fixed (h e m).1).symm.trans (.ball fixed (h e m).2)
  exact atTime.merged pos (Rat.le_of_lt wp)

end Orienteering.Discount.Landmark
