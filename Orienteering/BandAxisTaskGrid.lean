import Orienteering.BandAxisTaskPair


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


def taskGrid (I : Instance V) (t : Landmarks.Task V) (η : Rat) (h j m : Nat)
    (steps : List (Rat × Rat)) :=
  collect (taskPair I t η h j m) steps

theorem task_grid_eq (I : Instance V) (t : Landmarks.Task V) (η limit : Rat)
    (h j m : Nat) (js : List Job) :
    (taskGrid I t η h j m (neighbors (grid js limit η m))).out = t.all I js limit η m := by
  simp only [taskGrid,collect_out,task_pair_eq,Landmarks.Task.all]

theorem task_grid_le (a : ListsAt I task h) (num : (neighbors (grid js limit η m)).length ≤ K)
    (j : Nat) :
    Fits (taskGrid I task η h j m (neighbors (grid js limit η m)))
      (repeated K (taskPairCost task.pairs task.samples I.vertices.length h j m)) := by
  apply fits_collect num
  rintro ⟨l,r⟩ mem
  have z := ordered_gap (top_nonnegative limit js) (neighbor_pair.mp mem)
  exact task_pair_le a z.low z.order η j m

def gridCost (c : Config) (N : Nat) :=
  repeated (gridCount (c.order N))
    (taskPairCost c.n c.k N (Landmark.allBound c.n c.k N) (vetCost (2*c.k+3)) (c.ticks N))

theorem grid_cost_poly (c : Config) : Poly (gridCost c) :=
  repeated_poly (composed grid_poly c.order_poly)
    (task_pair_poly (Landmark.all_poly c.n c.k) c.ticks_poly c.n c.k (vetCost (2*c.k+3)))

theorem guess_lists (wp : 0 < cnf.width) (mem : guess ∈ Landmarks.guesses I cnf.k) (x y : V) :
    ListsAt (guess.data cnf I x) (guess.taskOf cnf x y)
      (Landmark.allBound cnf.n cnf.k I.vertices.length) :=
  ⟨Landmarks.count_rows mem (Rat.le_of_lt wp) x y,
    ⟨Nat.zero_le _,Nat.le_refl _,Nat.le_refl _⟩,(guess_lengths mem).2⟩

def localGrid (c : Config) (I : Instance V) (x y : V) :=
  neighbors (grid (c.jobs I x y) (extent I c.width)
    (c.step I.vertices.length) (c.ticks I.vertices.length))

theorem local_grid_le (c : Config) (I : Instance V) (x y : V) :
    (localGrid c I x y).length ≤ gridCount (c.order I.vertices.length) :=
  Nat.le_trans (neighbor_length _) (grid_count (c.job_size I x y) _ _)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
