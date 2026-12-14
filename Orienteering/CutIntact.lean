import Orienteering.CutField
import Orienteering.MixFee
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}

variable {F : Rat → Rat} {offset : Rat}

variable {l r limit : Rat} {js : List Job} {rs : List Rat} {flags : List (V → Bool)}

variable {xs : List V} {ins outs : Pairs V}

variable {ys vs ls rs₀ : List V} {f : V → Bool} {a : V} {R γ : Rat}

variable {i j : V} {lo hi : List V}

open Completion.Restricted Completion.Mix
variable {step : Frame V} {H : Pairs V}


/-- A cut at or after the sampling time is constant on each sampled block. -/
def Intact (q : State V) (D : Region V) :=
  ∀ v w, q.rep v = q.rep w → (D v ↔ D w)

def broken (q : State V) (D : Region V) : Rat :=
  if Intact q D then 0 else 1

omit [DecidableEq V] in
theorem broken_nn (q : State V) (D : Region V) : 0 ≤ broken q D := by
  unfold broken; split <;> grind

omit [DecidableEq V] in
theorem intact_zero (safe : Intact q D) (joined : Merged q ins) : count D ins = 0 := by
  refine Eq.trans (congr_total _ ?_) (sum_zero _)
  intro e m
  exact if_pos (safe _ _ (joined e m))

theorem break_rate (a : Sound I A step.before) (nn : 0 ≤ step.move.1)
    (q : State V) (x y : V) :
    period step.before step.move.1 (restrictTo x y (broken q)) ≤ 2 * Completion.Mix.early q step := by
  unfold Completion.Mix.early
  split
  · next lt =>
    have z : period step.before step.move.1 (restrictTo x y (broken q)) = 0 := by
      refine Eq.trans (congr_total _ ?_) (sum_zero _)
      intro r _
      have safe : Intact q (step.before.cell r) := by
        intro v w e
        simp only [State.cell,lt e]
      rw [restrictTo,broken,if_pos safe]
      split <;> rw [Rat.zero_mul]
    rw [z,Rat.mul_zero]; exact Rat.le_refl
  have small : ∀ D, restrictTo x y (broken q) D ≤ across x y D := by
    intro D
    unfold restrictTo broken across indicator
    split <;> (try split) <;> grind
  apply Rat.le_trans (period_le _ nn small)
  rw [edge_period a]
  unfold State.increase
  split <;> (try split) <;> (try split) <;> grind

/-- Charge all windows together. Before the sampling time the two
terminal blocks are the only blocks which can separate the terminals. -/
theorem broken_price (a : History I A lam fs s) (cl : Clock fs q t) (x y : V) :
    prices fs (restrictTo x y (broken q)) ≤ 2*t := by
  have h := initial_time cl (fun _ m => (a.snapshot m).delay)
  have le : prices fs (restrictTo x y (broken q)) ≤ total (fun d => 2*Completion.Mix.early q d) fs := by
    apply sum_le
    intro d m
    exact break_rate (a.snapshot m).sound (a.snapshot m).delay q x y
  rw [total_scale] at le
  grind

theorem Layers.broken_le (lay : Layers fs (run I A lam).periods (run I A lam).last x y ρ ds)
    (pos : 0 ≤ lam) (nn : 0 ≤ t) :
    mass ds (broken (sample I A lam t)) ≤ 2*t :=
  Rat.le_trans (lay.bound _ (broken_nn _))
    (broken_price (record I A pos).1 (clock I A pos nn) x y)

end

end Orienteering.Growth.Cuts
