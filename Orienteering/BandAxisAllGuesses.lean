import Orienteering.BandAxisGuessPaths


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


/-- Price jobs are generated for precisely the list that also
generates walks. The same neighbor list is reused for every guess. -/
def gridForGuesses (c : Config) (I : Instance V) (x y : V)
    (gs : List (Landmarks.Guess V)) :=
  let n := I.vertices.length
  let js := gs.map fun z => z.priceJob c I x y
  let t := Fields.table js (extent I c.width) (c.step n) (c.ticks n)
  (⟨neighbors t.out,screenCost c n*(t.work+16*(t.out.length+gs.length+1))⟩ : Result _)

def localPricesRate (c : Config) (N : Nat) :=
  screenCost c N*(Fields.amount (c.order N)+16*(gridCount (c.order N)+Landmarks.guessCount N c.k+1))

theorem grid_for_guesses (c : Config) (I : Instance V) (x y : V) :
    let t := gridForGuesses c I x y (Landmarks.guesses I c.k)
    t.out = localGrid c I x y ∧ t.work ≤ localPricesRate c I.vertices.length := by
  intro t
  have a := c.job_size I x y
  simp only [t,gridForGuesses,Fields.table_eq]
  exact ⟨rfl,Nat.mul_le_mul_left _ (Nat.add_le_add (Fields.table_le a _ _)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add (grid_count a _ _)
      (Landmarks.guesses_bound I c.k)))))⟩

theorem local_prices_poly (c : Config) : Poly (localPricesRate c) :=
  let t := c.order_poly
  let a := ((composed grid_poly t).plus (Config.guess_poly c.k)).plus (constant 1)
  (screen_cost_poly c).times ((composed Fields.amount_poly t).plus ((constant 16).times a))

def landWalks (c : Config) (I : Instance V) (x y : V) :=
  let a := landmarkGuesses I c.k
  let z := gridForGuesses c I x y a.out
  charged (a.work+z.work+16) (collect (guessPaths c I x y z.out) a.out)

def walksCost (c : Config) (N : Nat) :=
  guessWork c.k N+localPricesRate c N+16+repeated (Landmarks.guessCount N c.k) (guessPathsRate c N)+4

theorem land_walks_eq (c : Config) (I : Instance V) (x y : V) :
    (landWalks c I x y).out = c.walks I x y := by
  simp only [landWalks,charged,(guess_spec ..).1,(grid_for_guesses ..).1,
    collect_out,guess_paths_eq,Config.walks]

theorem land_walks_le (wp : 0 < cnf.width) (I : Instance V) (x y : V) :
    Fits (landWalks cnf I x y) (walksCost cnf I.vertices.length) := by
  have a := guess_spec I cnf.k
  have t := grid_for_guesses cnf I x y
  simp only [landWalks,a.1,t.1]
  exact charge_le (Nat.add_le_add_right (Nat.add_le_add a.2.work t.2) 16)
    (fits_collect (Landmarks.guesses_bound I cnf.k) (fun _ mem => guess_paths_le wp mem x y))

theorem walks_cost_poly (c : Config) : Poly (walksCost c) :=
  let a := (guess_work_poly c.k).plus (local_prices_poly c)
  let b := repeated_poly (Config.guess_poly c.k) (guess_paths_poly c)
  ((a.plus (constant 16)).plus b).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
