import Orienteering.BandAxisTaskGrid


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


def restoreEntry (c : Config) (I : Instance V) (x : V) (w : Landmarks.Guess V)
    (e : DP.Arc V) :=
  (⟨e.emit.tail.filterMap (w.recover c I x),12*(e.emit.length+1)⟩ : Result _)

def guessPaths (c : Config) (I : Instance V) (x y : V) (steps : List (Rat × Rat))
    (w : Landmarks.Guess V) :=
  let N := I.vertices.length
  let h := Landmark.allBound c.n c.k N
  let z := taskGrid (w.data c I x) (w.taskOf c x y) (c.step N) h (vetCost (2*c.k+3)) (c.ticks N) steps
  let out := Meter.walk (restoreEntry c I x w) z.out
  (⟨out.out,screenCost c N*(z.work+out.work+32)⟩ : Result _)

theorem guess_paths_eq (c : Config) (I : Instance V) (x y : V) (w : Landmarks.Guess V) :
    (guessPaths c I x y (localGrid c I x y) w).out =
      w.paths c I x y (c.jobs I x y) (extent I c.width)
        (c.step I.vertices.length) (c.ticks I.vertices.length) := by
  simp only [guessPaths,localGrid,task_grid_eq,walk_out,restoreEntry,Landmarks.Guess.paths]

def guessPathsRate (c : Config) (N : Nat) :=
  let a := gridCost c N
  let b := counted a (12*(Payload.landSize c.n c.k N+1))
  screenCost c N*(a+b+32)+a

theorem guess_paths_le (wp : 0 < cnf.width) (mem : guess ∈ Landmarks.guesses I cnf.k) (x y : V) :
    Fits (guessPaths cnf I x y (localGrid cnf I x y) guess) (guessPathsRate cnf I.vertices.length) := by
  let N := I.vertices.length
  let h := Landmark.allBound cnf.n cnf.k N
  let z := taskGrid (guess.data cnf I x) (guess.taskOf cnf x y) (cnf.step N) h
    (vetCost (2*cnf.k+3)) (cnf.ticks N) (localGrid cnf I x y)
  have a := guess_lists wp mem x y
  have gz : Fits z (gridCost cnf N) := task_grid_le a (local_grid_le cnf I x y) (vetCost (2*cnf.k+3))
  have sz : ∀ e ∈ z.out, (restoreEntry cnf I x guess e).work ≤
      12*(Payload.landSize cnf.n cnf.k N+1) := by
    intro e m
    unfold z localGrid at m
    rw [task_grid_eq] at m
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Payload.all a.counted m))
  have b := mapped gz.size sz
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add gz.work b.work) 32)) (Nat.le_add_right ..),?_⟩
  simp only [guessPaths,walk_out,List.length_map]
  exact Nat.le_trans gz.size (Nat.le_add_left ..)

theorem guess_paths_poly (c : Config) : Poly (guessPathsRate c) :=
  let a := grid_cost_poly c
  let w := Payload.cap_poly ((constant 7).times (Landmark.all_poly c.n c.k))
  let b := counted_poly a ((constant 12).times (w.plus (constant 1)))
  ((screen_cost_poly c).times ((a.plus b).plus (constant 32))).plus a

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
