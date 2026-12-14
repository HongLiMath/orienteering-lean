import Orienteering.LandmarkSchedule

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


theorem job_fixed (I : Instance V) (A : V → Bool) (lam w : Rat) (u v : V) (ys : List V)
    (z : V) (m : z ∈ route u v ys) : (jobAt I A lam w u v ys).fixed z :=
  pin_fixed _ m

theorem job_narrow (I : Instance V) (A : V → Bool) (lam w : Rat) (u v : V) (ys : List V) :
    Narrow I (jobAt I A lam w u v ys).zone (500*w) := band_width I u w

variable (sched : Schedule I A w B u v xs ys n k chosen)
include sched in
theorem Schedule.ordinary (lo : 0 ≤ lam) (wp : 0 < w) (size : 25000000000000000*w ≤ B) :
    let r := jobAt I A lam w u v ys
    Ordinary I r (chosen lam).anchors (500*w) B (steps u v xs) (short I r B (chosen lam)) :=
  Landmark.ordinary (sched lam lo).2 (job_fixed I A lam w u v ys) lo (job_narrow I A lam w u v ys) (by grind) (by grind)

include sched in
theorem Schedule.chain (wp : 0 < w) (size : 25000000000000000*w ≤ B)
    (grid : Mix.Grid I (jobAt I A lam w u v ys).fixed x lam t η limit m js) :
    let r := jobAt I A lam w u v ys
    Through (Step I r.fixed (r.frames I) (route u v ys) r.zone
      (floorGain I r (500*w) η (steps u v xs))) (movesAt I A lam t w B u v ys n k)
      (shortAt I A lam w B u v ys (chosen lam)) (shortAt I A t w B u v ys (chosen t)) := by
  obtain ⟨ml,l⟩ := sched lam grid.sides.1
  obtain ⟨mr,r⟩ := sched t grid.sides.2.2
  have ord := menu_nested (rows_mem.mp ml) (rows_mem.mp mr)
  have step := transit_spec (t := t) (r := jobAt I A lam w u v ys) grid l r
    (job_fixed I A lam w u v ys) ord (job_narrow I A lam w u v ys) (by grind) (by grind)
  apply step.mono
  intro e me
  exact List.mem_flatMap.mpr ⟨_,ml,List.mem_flatMap.mpr ⟨_,mr,me⟩⟩

end Orienteering.Discount.Landmark
