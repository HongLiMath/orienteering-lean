import Orienteering.LandmarkEnds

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

variable (geom : FitsAt I task)


include h in
theorem in_pair (lo : 0 ≤ l) (hi : 0 ≤ r) (m : Nat) (η : Rat) :
    bothEnds I task.activeSet task.plan l r (task.paths I l (chosen l))
      (task.paths I r (chosen r)) (task.between I l r η m) ⊆ task.candidates I l r η m := by
  intro e me
  rcases List.mem_append.mp me with a | b
  · apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    rcases List.mem_append.mp a with ml | mr
    · exact .inl (List.mem_flatMap.mpr ⟨_,(h.sched l lo).1,ml⟩)
    exact .inr (List.mem_flatMap.mpr ⟨_,(h.sched r hi).1,mr⟩)
  exact List.mem_append.mpr (.inr b)

include h mesh sizes outside geom in
theorem at_pair (adj : Consecutive (grid js limit η m) l r) (rn : 0 ≤ ρ)
    (left : Listed I task.activeSet task.plan l task.diam zs p)
    (right : Listed I task.activeSet task.plan r task.diam zs p') :
    let a := task.activeSet
    let b := task.plan
    let H := task.paths I l (chosen l)
    let K := task.paths I r (chosen r)
    let fee := allowance I.vertices.length h₀ task.diam η ρ
    DP.Menu (4*l) 0 (⟨reward I b.x b.y zs,baseline I b zs + fee,
      outputAt I a (reroute b H) l p,outputAt I a (reroute b K) r p',
      task.candidates I l r η m⟩ : DP.Slot V) := by
  have g := h.gridAt mesh adj
  obtain ⟨low,_,high⟩ := g.sides
  obtain ⟨us,lo⟩ := (record I task.activeSet low).1.ledger
  obtain ⟨ws,hi⟩ := (record I task.activeSet high).1.ledger
  have before := end_price low left (pair_for h mesh geom adj lo hi low).leftRules
    (realized h geom low low)
  have after := end_price high right (pair_for h mesh geom adj lo hi high).rightRules
    (realized h geom high high)
  have cost := adjusted_allowance h mesh sizes outside adj lo hi
  have result := assemble (δ := 0) (lines := task.between I l r η m)
    low before after
    (fun slot target base items => interval (b := task.plan) (slot := slot)
      h.sched h.wp h.large g h.time (geom l low) lo hi h.incl
      left.mem left.cut right.cut target base items)
    (ordinary_allowance h low mesh.nn rn lo h₀)
    (ordinary_allowance h high mesh.nn rn hi h₀)
    (by rw [Rat.add_zero]; exact cost)
  exact Loops.widen result (in_pair h low high m η)

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
