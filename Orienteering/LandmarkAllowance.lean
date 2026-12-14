import Orienteering.LandmarkCandidateCount

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

variable {width budget₀ : Rat} {chosen : Rat → Landmark.Proposal V}

variable {p' : V → Bool} {h₀ : Nat} {ρ : Rat}

variable {task : Task V} {idx : Nat} {points : List V} {a : V} {size₀ : Rat}

variable (h : Sampled I task xs zs chosen) (mesh : Mesh I task js limit η m)
  (sizes : Counts I task h₀) (outside : Outside I task xs zs js limit η ρ)


include h in
theorem ordinary_allowance (pos : 0 ≤ lam) (nn : 0 ≤ η) (rn : 0 ≤ ρ)
    (lg : Ledger I task.activeSet lam (run I task.activeSet lam).periods
      (run I task.activeSet lam).last us) (q₀ : Nat) :
    ordinaryFee (reroute task.plan (task.paths I lam (chosen lam))) I
      (run I task.activeSet lam).periods us zs (chosen lam).anchors (2*task.diam)
        (fun _ => 0) (fun _ => 0) η ≤ allowance I.vertices.length q₀ task.diam η ρ := by
  have ord := h.sched.ordinary pos h.wp h.large
  have low : 10000000000*task.diam ≤
      Loops.saving I (run I task.activeSet lam).periods (chosen lam).anchors
        (task.paths I lam (chosen lam)) +
      objective (metric I) (increments (run I task.activeSet lam).periods) 1 (steps task.u task.v xs) :=
    ord.room
  have paid := interior_slack (record I task.activeSet pos).1 lg h.sub
  have nz : 0 ≤ objective (metric I) (increments (run I task.activeSet lam).periods) 1
      (steps task.u task.v xs) :=
    inside_pos (I := I) (r := task.jobData I lam) pos _
  have tm := h.time
  have e := error_pos I.vertices.length nn
  have extra₀ := (extra_le I.vertices.length (4*q₀+6*I.vertices.length+1) η task.diam 0 0 nn).1
  simp only [ordinaryFee,reroute,sum_zero,allowance]
  grind

include h mesh sizes outside in
theorem adjusted_allowance (adj : Consecutive (grid js limit η m) l r)
    (lo : Ledger I task.activeSet l (run I task.activeSet l).periods
      (run I task.activeSet l).last us)
    (hi : Ledger I task.activeSet r (run I task.activeSet r).periods
      (run I task.activeSet r).last ws) :
    let gain := floorGain I (task.jobData I l) task.diam η (steps task.u task.v xs)
    let K := task.paths I r (chosen r)
    Loops.cost task.plan I task.activeSet l r η task.diam us ws zs
        (fun _ => 0) (fun _ => 0) (2*task.diam) gain 0 K.length ≤
      allowance I.vertices.length h₀ task.diam η ρ := by
  have pair := h.gridAt mesh adj
  have info := local_gap mesh.here adj
  have cr := outside l info.low (Rat.le_trans info.order info.highBound) us lo
  let K := task.paths I r (chosen r)
  have cost := cost_bound (settings := task.jobData I l) (b := task.plan) pair lo hi h.sub cr
    task.diam (2*task.diam) task.diam (fun _ => 0) (fun _ => 0) K.length
  have small : K.length ≤ 4*h₀ := sizes.small pair.sides.2.2 (h.sched _ pair.sides.2.2).1
  have allow := Loops.extra_mono small I.vertices.length mesh.nn task.diam 0 0
  have charge := Rat.mul_nonneg (show (0:Rat) ≤ (I.vertices.length:Rat) from Rat.natCast_nonneg)
    (Rat.le_trans mesh.nn (charge_ge I.vertices.length mesh.nn))
  apply Rat.le_trans cost
  simp only [sum_zero,allowance]
  grind

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
