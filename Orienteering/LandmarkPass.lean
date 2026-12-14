import Orienteering.LandmarkSequence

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

variable {idx : Nat} {chosen : Rat → Proposal V}


theorem moved_saving (g : Mix.Grid I r.fixed x r.price t η limit m js)
    (a : Ordinary I {r with price := t} anc D B es ts) (dp : 0 < D) :
    floorGain I r D η es ≤ Loops.saving I (r.frames I) anc (arcs ts) := by
  let r₂ := {r with price := t}
  have h : insideCost I r₂ es ≤ insideCost I r es + 4*Param.error I.vertices.length η :=
    (shift g g.sides.1 g.sides.2.2 es).2
  have tr : Loops.saving I (r₂.frames I) anc (arcs ts) - 8*Param.error I.vertices.length η ≤
      Loops.saving I (r.frames I) anc (arcs ts) := Loops.transfer g a.extra.paths
  have room : 10000000000*D ≤ Loops.saving I (r₂.frames I) anc (arcs ts) +
      insideCost I r₂ es := a.room
  unfold floorGain
  grind

theorem Schedule.last (sched : Schedule I A w B u v xs ys n k chosen)
    (wp : 0 < w) (size : 25000000000000000*w ≤ B)
    (grid : Mix.Grid I (jobAt I A lam w u v ys).fixed x lam t η limit m js) :
    let r := jobAt I A lam w u v ys
    let H := shortAt I A t w B u v ys (chosen t)
    Loops.Extra I r.fixed (route u v ys) (accepts r.zone.allowed) H ∧
    Rooted I r.fixed (chosen t).anchors H ∧
    floorGain I r (500*w) η (steps u v xs) ≤ Loops.saving I (r.frames I) (chosen t).anchors H := by
  have q := sched.ordinary grid.sides.2.2 wp size
  exact ⟨enlarge q.extra (sched t grid.sides.2.2).2.subset,q.extra.paths,
    moved_saving (r := jobAt I A lam w u v ys) (t := t) grid q (by grind)⟩

end Orienteering.Discount.Landmark
