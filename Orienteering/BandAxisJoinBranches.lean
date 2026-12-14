import Orienteering.BandAxisBuildLane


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


def runLane (s : Calibration.Choice) (I : Instance V) (a b : V)
    (hR : 0 < R) (j : Mode) : Result (Program.Network V) :=
  runSub (config s) I a b (stepsize s) (s.mesh R) (radiusOf R j) R (Calibration.valid s j hR).nn

def laneWork (s : Calibration.Choice) := subWork (config s) (stepsize s)

theorem run_lane_spec (s : Calibration.Choice) (I : Instance V) (a b : V)
    (hR : 0 < R) (j : Mode) :
    (runLane s I a b hR j).out = lane s I a b hR j ∧
      (runLane s I a b hR j).work ≤ laneWork s I.vertices.length :=
  run_sub_spec (config s) I a b (stepsize s) (s.mesh R) (radiusOf R j) R (Calibration.valid s j hR).nn

theorem lane_work_poly (s : Calibration.Choice) : Poly (laneWork s) := sub_work_poly ..

def joinNets (x y : Result (Program.Network V)) : Result (Program.Network V) :=
  let z := Program.Parallel.combine x.out y.out
  ⟨z,x.work+y.work+32*(x.out.arcs.length+y.out.arcs.length+1)⟩

def joinCost (k h n m : Nat) := k+h+32*(n+m+1)

omit [DecidableEq V] in
theorem join_nets_le {x y : Result (Program.Network V)} (a : x.work ≤ k) (b : y.work ≤ h)
    (l : FitsSize x.out n) (r : FitsSize y.out m) :
    (joinNets x y).work ≤ joinCost k h n m ∧ FitsSize (joinNets x y).out (joint n m) :=
  ⟨Nat.add_le_add (Nat.add_le_add a b)
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add l.arcs r.arcs))),l.together r⟩

theorem join_cost_poly {f g u v : Nat → Nat}
    (a : Poly f) (b : Poly g) (l : Poly u) (r : Poly v) :
    Poly fun n => joinCost (f n) (g n) (u n) (v n) :=
  (a.plus b).plus ((constant 32).times ((l.plus r).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
