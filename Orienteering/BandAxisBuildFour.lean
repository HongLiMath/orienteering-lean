import Orienteering.BandAxisBuildLarge


namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}


variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}

variable {ds₁ : List F} {f₁ : F → Result Bool} {e₁ : V × V} {gap : Gap.Slot V}
    {gs : List (Gap.Slot V)} {fs : List (Frame V)} {s : State V} {ok : V × V → Bool}


open Virtual
variable {choices leftSide rightSide pool₀ bank₀ : List (List (Trip V))} {E P Z F₀ : Nat}

variable {entries : List (Request V)} {req : Request V} {steps : List (Rat × Rat)}
    {ports : List (Port V)} {draft : Draft V} {offers : List (Proposal V)}

open Calibration
variable {s₀ : Calibration.Choice} {hR : 0 < R} {mode : Mode} {pt₁ pt₂ : Node V m}

open Accuracy (times stepSize extent rounds)
variable {cnf : Series.Landmarks.Config} {guess : Series.Landmarks.Guess V}
    {points marks lo₀ hi₀ : List V} {wp : 0 < cnf.width}

open Carve.Band.Boundary.Whole.Sweep.Metered
variable {items : List (Plain V)} {pl : Plain V} {p₀ : Port V}

open Series.Landmarks
variable {ds₀ : List (Series.Landmarks.Guess V)} {fx : V → Bool}
   {price₀ : Rat} {key : Nat}

variable {d₁ : Landmark.Settings V} {f₂ f₃ : Landmark.Proposal V}
    {task : Landmarks.Task V} {lg : List (Landmark.Entry V)} {cheap : Bool}
    {m₁ m₂ n₁ n₂ : Nat} {edges₀ : Pairs V}

variable {fs₁ fs₂ : List (Landmark.Proposal V)} {p₁ p₂ : Growth.Record V}
    {D₁ D₂ : Nat}


def makeFour (s : Calibration.Choice) (I : Instance V) (a b : V) (hR : 0 < R) :=
  let u := buildLarge (settingFor breadth (level s) R) I a b R
  let p := runLane s I a b hR
  joinNets u (joinNets (p .regular) (joinNets (p .saturated) (p .dense)))

def produce (s : Calibration.Choice) (I : Instance V) : Source V :=
  fun a b R =>
    if hR : 0 < R then
      let z := makeFour s I a b hR
      ⟨z.out,z.work+128⟩
    else ⟨⟨0,[]⟩,2⟩

theorem produce_eq (s : Calibration.Choice) (I : Instance V) :
    generated (produce s I) = Calibration.builder s I := by
  funext a b R
  unfold generated produce Calibration.builder
  split
  · next hR =>
    simp only [makeFour,joinNets,(build_network breadth (level s) I a b hR).1,
      (run_lane_spec s I a b hR _).1,Calibration.four]
  rfl

def builderCost (s : Calibration.Choice) (N : Nat) :=
  let w := laneWork s N
  let k := laneSize s N
  let z := joinCost w (joinCost w w k k) k (joint k k)
  joinCost (largeWork (settingFor breadth (level s) 0) N) z (largeCap breadth (level s) N)
    (joint k (joint k k))+128

theorem builder_cost_poly (s : Calibration.Choice) : Poly (builderCost s) :=
  let w := lane_work_poly s
  let k := lane_poly s
  let z := join_cost_poly w (join_cost_poly w w k k) k (joint_poly k k)
  (join_cost_poly (large_work_poly _) z (large_poly _ _)
    (joint_poly k (joint_poly k k))).plus (constant 128)

theorem produce_le (s : Calibration.Choice) (I : Instance V) (a b : V)
    (ne : a ≠ b) (R : Rat) (mem : R ∈ Grid.radii I) :
    (produce s I a b R).work ≤ builderCost s I.vertices.length := by
  unfold produce
  split
  · next hR =>
    have u := build_network breadth (level s) I a b hR
    have p := run_lane_spec s I a b hR
    have sizes (j : Mode) : FitsSize (runLane s I a b hR j).out (laneSize s I.vertices.length) := by
      rw [(p j).1]; exact lane_size s I a b hR j
    have t := join_nets_le (p .saturated).2 (p .dense).2 (sizes .saturated) (sizes .dense)
    have v := join_nets_le (p .regular).2 t.1 (sizes .regular) t.2
    have z := large_size I breadth (level s) ne mem
    rw [← u.1] at z
    exact Nat.add_le_add_right (join_nets_le u.2 v.1 z v.2).1 _
  exact Nat.le_trans (show 2 ≤ 128 by decide) (Nat.le_add_left ..)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
