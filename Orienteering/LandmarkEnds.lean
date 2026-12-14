import Orienteering.LandmarkAllowance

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

def FitsAt (I : Instance V) [DecidableEq V] (d : Task V) :=
  ∀ lam, 0 ≤ lam → Fits I d.activeSet d.plan lam d.diam d.pins (d.jobData I lam).zone
      0 (2*d.diam) (fun _ => 0) (fun _ => 0)

variable (geom : FitsAt I task)

theorem end_price (pos : 0 ≤ lam) (d : Listed I A b lam t zs p)
    (a : Allowed I A lam μ (Param.charge I.vertices.length η) (run I A lam).periods
      (run I A lam).last rows (vertices b.x b.y zs) ps)
    (ready : Realized I A b (sample I A lam t) anchors β W L R H) :
    PricedEnd I A b lam μ zs p H
      (ordinaryFee (reroute b H) I (run I A lam).periods rows zs anchors W L R η) := by
  have ok := domain d.cut.sub ready.merged ready.paths
  obtain ⟨credit,le⟩ := plain_spec (b := reroute b H) (xs := inBlock I p)
    a ok d.cut.block ready.suit (Growth.connected I pos ready.suit.fixed) ready.paths
  refine ⟨List.mem_map.mpr ⟨p,d.mem,rfl⟩,credit,?_⟩
  simp only [outputAt,ordinaryFee,baseline,reroute] at le ⊢
  grind



/- The selected paths are priced using their own anchors, even
when the other end of the range uses a different set of anchors. -/
include h geom in
theorem realized (pos : 0 ≤ l) (hi : 0 ≤ r) :
    Realized I task.activeSet task.plan (sample I task.activeSet l task.diam)
      (chosen r).anchors 0 (2*task.diam) (fun _ => 0) (fun _ => 0)
      (task.paths I r (chosen r)) := by
  have e := (h.sched.ordinary hi h.wp h.large).extra
  have ok := geom l pos (task.paths I r (chosen r)) (Landmark.enlarge e (h.sched r hi).2.subset)
  exact ⟨ok.merged,e.paths.anchored,ok.suit⟩

include h mesh geom in
theorem pair_for (adj : Consecutive (grid js limit η m) l r)
    (lo : Ledger I task.activeSet l (run I task.activeSet l).periods
      (run I task.activeSet l).last us)
    (hi : Ledger I task.activeSet r (run I task.activeSet r).periods
      (run I task.activeSet r).last ws) (pos : 0 ≤ lam) :
    Pair I task.activeSet (reroute task.plan (task.paths I lam (chosen lam))) l r η limit
      task.diam m js us ws (chosen lam).anchors zs 0 (2*task.diam) (fun _ => 0) (fun _ => 0) := by
  have p := h.gridAt mesh adj
  have q := realized h geom p.sides.1 pos
  exact ⟨p,lo,hi,h.time,q.merged,q.paths,q.suit,h.incl⟩

include h mesh geom in
theorem end_credit (adj : Consecutive (grid js limit η m) l r)
    (d : Listed I task.activeSet task.plan r task.diam zs p) :
    (outputAt I task.activeSet (reroute task.plan (task.paths I r (chosen r))) r p).credit =
      atPlan I task.activeSet task.plan r p (task.paths I r (chosen r)) := by
  have grid := h.gridAt mesh adj
  obtain ⟨us,lo⟩ := (record I task.activeSet grid.sides.1).1.ledger
  obtain ⟨ws,hi⟩ := (record I task.activeSet grid.sides.2.2).1.ledger
  have pos := grid.sides.2.2
  have pair := pair_for h mesh geom adj lo hi pos
  exact (end_price pos d pair.rightRules (realized h geom pos pos)).credit

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
