import Orienteering.LandmarkTask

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


structure Mesh (I : Instance V) [DecidableEq V] (task : Task V)
    (js : List Job) (limit η : Rat) (m : Nat) : Prop where
  here : job I task.activeSet ∈ js
  nn : 0 ≤ η
  cap : limit ≤ (m:Rat)*η
  diam : ∀ y, I.d task.plan.x y ≤ limit

def Outside (I : Instance V) [DecidableEq V] (task : Task V) (xs zs : List V)
    (js : List Job) (limit η ρ : Rat) :=
  Cuts.AllPrices I task.activeSet (top limit js) task.plan.x task.plan.y zs
    (steps task.u task.v xs) (12*ρ + 4*task.diam + Param.error I.vertices.length η)

variable (h : Sampled I task xs zs chosen) (mesh : Mesh I task js limit η m)

include h in
theorem Sampled.root : task.activeSet task.plan.x :=
  keep h.start task.u task.v task.marks

include h in
theorem Sampled.last : task.activeSet task.plan.y :=
  keep h.finish task.u task.v task.marks

include h in
theorem Sampled.time : 0 ≤ task.diam :=
  Rat.mul_nonneg (by decide) (Rat.le_of_lt h.wp)

include h mesh in
theorem Sampled.gridAt (adj : Consecutive (grid js limit η m) l r) :
    Mix.Grid I task.activeSet task.plan.x l r η limit m js :=
  ⟨mesh.here,adj,h.root,mesh.nn,mesh.cap,mesh.diam⟩

include h mesh in
theorem split {core : List Job} (nn : 0 ≤ ρ)
    (near : Cuts.closeToEnds I p task.plan.x task.plan.y ρ)
    (here : job (Cuts.muted I p) task.activeSet ∈ core)
    (big : top limit js ≤ top limit core) :
    Cuts.Around I task.plan.x task.plan.y ρ zs (protect I task.u task.width)
      (Cuts.catalog (Cuts.muted I p) task.activeSet core limit η m) ∨
      Outside I task xs zs js limit η ρ := by
  have ok := Rat.le_of_lt h.wp
  rcases Cuts.uniform_split (limit := limit) h.root h.last nn near here mesh.nn
    (fun z => Rat.le_trans (mesh.diam z) mesh.cap) h.time h.sub
    (central_join ok h.central task.fixed task.v task.marks)
    (protect_join ok task.fixed task.u task.v task.marks) with cut | bound
  · exact .inl cut
  exact .inr (fun lam a b => bound lam a (Rat.le_trans b big))

include h mesh in
theorem split_here (nn : 0 ≤ ρ) :
    Cuts.Around I task.plan.x task.plan.y ρ zs (protect I task.u task.width)
      (Cuts.catalog I task.activeSet js limit η m) ∨
      Outside I task xs zs js limit η ρ := by
  exact split (core := js) (p := fun _ => true) h mesh nn (by simp [Cuts.closeToEnds])
    mesh.here Rat.le_refl

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
