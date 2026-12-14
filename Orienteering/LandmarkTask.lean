import Orienteering.LandmarkNeighborhood
import Orienteering.SeriesColumn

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


/-- The plan is the input to forest completion. Only the guessed
landmarks, and not the subpath they sample, enter the program. -/
structure Task (V : Type) where
  plan : Plan V
  fixed : V → Bool
  u : V
  v : V
  marks : List V
  width : Rat
  goal : Rat
  pairs : Nat
  samples : Nat

namespace Task
def pins (d : Task V) := route d.u d.v d.marks
def activeSet (d : Task V) [DecidableEq V] := active d.fixed d.u d.v d.marks
def diam (d : Task V) := 500*d.width
def jobData (d : Task V) (I : Instance V) (lam : Rat) :=
  jobAt I d.fixed lam d.width d.u d.v d.marks
def entries (d : Task V) (I : Instance V) (lam : Rat) :=
  rowsAt I d.fixed lam d.width d.u d.v d.marks d.pairs d.samples
def paths (d : Task V) (I : Instance V) (lam : Rat) :=
  shortAt I d.fixed lam d.width d.goal d.u d.v d.marks
def ends (d : Task V) (I : Instance V) (lam : Rat) :=
  (d.entries I lam).flatMap fun f =>
    ordinaryList I d.activeSet (reroute d.plan (d.paths I lam f)) lam
def between (d : Task V) (I : Instance V) (l r η : Rat) (m : Nat) :=
  listAt I d.fixed d.plan l r η d.width d.goal d.u d.v d.marks m d.pairs d.samples
def candidates (d : Task V) (I : Instance V) (l r η : Rat) (m : Nat) :=
  d.ends I l ++ d.ends I r ++ d.between I l r η m
def all (d : Task V) (I : Instance V) (js : List Job) (limit η : Rat) (m : Nat) :=
  (neighbors (grid js limit η m)).flatMap fun p => d.candidates I p.1 p.2 η m

def pick (d : Task V) (I : Instance V) (choose : Rat → Landmark.Proposal V)
    (cut : Rat → V → Bool) (lam : Rat) :=
  outputAt I d.activeSet (reroute d.plan (d.paths I lam (choose lam))) lam (cut lam)
end Task

def allowance (N h : Nat) (D₀ η ρ : Rat) :=
  2*(12*ρ + 4*D₀ + Param.error N η) + 2*D₀ - 1000000000*D₀ +
    20*Param.error N η + extra N (4*h+6*N+1) η D₀ 0 0 +
    4*((N:Rat)*Param.charge N η)

/-- A certificate for the analysis. The sampled subpath can differ
from the interval whose whole reward must be met. -/
structure Sampled (I : Instance V) [DecidableEq V] (d : Task V) (xs zs : List V)
    (chosen : Rat → Landmark.Proposal V) : Prop where
  wp : 0 < d.width
  large : 25000000000000000*d.width ≤ d.goal
  start : d.fixed d.plan.x
  finish : d.fixed d.plan.y
  gap : 0 < d.plan.gaps.length
  incl : ∀ z, d.activeSet z → z ∈ route d.plan.x d.plan.y zs
  sub : (steps d.u d.v xs).Sublist (steps d.plan.x d.plan.y zs)
  central : Central I d.u d.width (steps d.u d.v xs)
  sched : Schedule I d.fixed d.width d.goal d.u d.v xs d.marks d.pairs d.samples chosen

def Counts (I : Instance V) [DecidableEq V] (d : Task V) (h : Nat) :=
  ∀ lam, 0 ≤ lam → Param.visits Landmark.units (d.entries I lam) ≤ h

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
