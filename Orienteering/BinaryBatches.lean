import Orienteering.BinaryRadiusNet

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}

open Growth.Completion.Restricted.Series
variable {cfg : Landmarks.Config}

open Program.Parallel (arc)
variable {other : Program.Network V} {Y : Net V} {t₀ : Nat}
    {D₁ D₂ : Eval (Net V)}

variable {S : Tables (Node V (stepsize σ))}

variable {J₀ : Tables (Node V (stepsize Calibration.choice))}
    {inputs : List Fraction} {prices : List Rat}
    {nets : List (Program.Network V)} {copies₀ : List (Net V)}


def batches (σ : Calibration.Choice) (I : Instance V) (s t : V) :=
  (pairs I.vertices).map fun u => batchFor σ I s t u.1 u.2

omit [DecidableEq V] in
theorem radii_eq (I : Instance V) :
    Grid.radii I = (pairs I.vertices).map (fun u => I.d u.1 u.2) := by
  simp only [Grid.radii,pairs,List.map_flatMap,List.map_map,Function.comp_def]

theorem same_map {U X W Y : Type} (f : X → Eval U) (g : Y → W) (b : Y → X)
    (a : List Y) {Q : U → W → Prop} (h : ∀ y, Q (f (b y)).out (g y)) :
    Paired Q (visit f (a.map b)).out (a.map g) := by
  induction a with
  | nil => exact .nil
  | cons y ys ih => exact .cons (h _) ih

theorem Data.all_radii (a : Data k T I B)
    (h : Data (subWidth (stepsize Calibration.choice) I.vertices.length k)
      J₀ (subdivide I (stepsize Calibration.choice)) 0) (ne : a₀ ≠ b₁) :
    let N := I.vertices.length
    let σ := Calibration.choice
    let z := visit (radiusNet σ T J₀ N k a₀ b₁) (batches σ I a₀ b₁)
    Paired (NetworkCopy (registerWidth N k)) z.out (networks I a₀ b₁) ∧
    z.work ≤ visitCost (N*N) (radiusNetCost σ N k) := by
  let N := I.vertices.length
  let σ := Calibration.choice
  have d (x y : V) := a.radius_net (σ := σ) h ne x y
  have l : emitBits N k (networkCap σ N) ≤ registerWidth N k :=
    Nat.le_trans (Nat.le_add_left ..) (register_ge ..)
  constructor
  · rw [networks_eq,radii_eq,List.map_map]
    exact same_map _ _ _ _ fun v => (d v.1 v.2).1.mono l
  · apply visit_work
    · intro u m
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
      exact (d v.1 v.2).2
    · rw [batches,List.length_map,pairs,pair_count]
      exact Nat.le_refl _

end Orienteering.Binary
