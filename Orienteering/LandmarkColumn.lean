import Orienteering.LandmarkAdjacent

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


/-- A single choice of the truncation block is used throughout the grid.
The proof chooses these blocks. The generator enumerates all of them. -/
theorem select_blocks (I : Instance V) (task : Task V) (root : task.activeSet task.plan.x)
    (zs : List V) :
    ∃ mask : Rat → V → Bool, ∀ lam, 0 ≤ lam →
      Listed I task.activeSet task.plan lam task.diam zs (mask lam) := by
  have ex (lam : Rat) : ∃ p, 0 ≤ lam → Listed I task.activeSet task.plan lam task.diam zs p := by
    by_cases ok : 0 ≤ lam
    · obtain ⟨p,m⟩ := listed_exists I task.activeSet task.plan ok task.diam root zs
      exact ⟨p,fun _ => m⟩
    exact ⟨fun _ => false,fun h => False.elim (ok h)⟩
  exact ⟨fun l => Classical.choose (ex l),fun l => Classical.choose_spec (ex l)⟩

include h mesh sizes outside geom in
theorem coherent (rn : 0 ≤ ρ) :
    ∃ pick, Loops.Coherent (grid js limit η m) (top limit js) 0
      (⟨reward I task.plan.x task.plan.y zs,
        baseline I task.plan zs + allowance I.vertices.length h₀ task.diam η ρ,
        task.all I js limit η m,pick⟩ : Loops.Column V) := by
  obtain ⟨mask,good⟩ := select_blocks I task h.root zs
  refine ⟨task.pick I chosen mask,?_,?_⟩
  · intro l r adj
    have sides := (h.gridAt mesh adj).sides
    have q := at_pair h mesh sizes outside geom adj rn (good _ sides.1) (good _ sides.2.2)
    exact Loops.widen q (lines := task.all I js limit η m)
      (fun _ me => List.mem_flatMap.mpr ⟨(l,r),neighbor_pair.mpr adj,me⟩)
  obtain ⟨ys,eq⟩ := first_last js limit η m
  have last : ∃ l, Consecutive (grid js limit η m) l (top limit js) := by
    rw [eq]
    clear eq
    suffices ∀ y : Rat, ∃ l, Consecutive (y::(ys ++ [top limit js])) l (top limit js) from this 0
    induction ys with
    | nil => exact fun y => ⟨y,[],[],rfl⟩
    | cons x xs ih =>
      intro y
      obtain ⟨l,as,bs,h⟩ := ih x
      exact ⟨l,y::as,bs,by rw [List.cons_append,List.cons_append,h]⟩
  obtain ⟨l,pair⟩ := last
  have pos := top_nonnegative limit js
  have d := good _ pos
  obtain ⟨rows,lg⟩ := (record I task.activeSet pos).1.ledger
  dsimp only [Task.pick]
  rw [end_credit h mesh geom pair d]
  exact Loops.clip_top mesh.here h.root mesh.diam lg d.cut _

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
