import Orienteering.LandmarkSwap
import Orienteering.SeriesReserveBridge
import Orienteering.Exterior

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

variable {G J : Pairs V} {P : Prune.Region V → Prop} {α : Rat}

open Growth.Completion
variable {r' : Settings V} {f' : Proposal V} {js : List Job} {limit : Rat}


/-- A change of multiplier affects the full interior objective
through one test in the price metric, even for a long comparison walk. -/
noncomputable def usage (es : Pairs V) (F : Prune.Region V) : Rat :=
  let c := Prune.Path.count F es
  if c ≤ 2 then (1/2)*c else 1

omit [DecidableEq V] in
theorem usage_weights (es : Pairs V) : Weights (usage es) := by
  constructor
  · have h : Prune.Path.count Prune.full es = 0 := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        unfold Prune.Path.count at *
        simp only [total,ih,Prune.Path.indicator,Prune.full]
        grind
    simp only [usage,h]
    split <;> grind
  intro F
  have := Prune.Path.count_nonneg F es
  unfold usage
  dsimp only
  have h : 2*((1/2)*Prune.Path.count F es) = Prune.Path.count F es := by grind
  split <;> grind

theorem usage_eq (hist : History I A lam fs s) (es : Pairs V) :
    objective (metric I) (increments fs) 1 es =
      total (metric I) es - 2 * prices fs (usage es) := by
  rw [objective,← price_table hist,← total_scale]
  apply congrArg (total (metric I) es - ·)
  apply congr_total
  intro b _
  simp only [usage,count_load,Rat.mul_one]
  split <;> grind

theorem shift (g : Mix.Grid I A x lam t η limit m js)
    (lo : 0 ≤ lam) (hi : 0 ≤ t) (es : Pairs V) :
    Param.Dist (objective (metric I) (increments (run I A lam).periods) 1 es)
      (objective (metric I) (increments (run I A t).periods) 1 es)
      (4*Param.error I.vertices.length η) := by
  rw [usage_eq (record I A lo).1,usage_eq (record I A hi).1]
  obtain ⟨a,b⟩ := endpoint_prices g.here g.pair g.fixed g.mesh
    (fun v => Rat.le_trans (g.diam v) g.cover) (usage_weights es)
  constructor <;> grind

end Orienteering.Discount.Landmark
