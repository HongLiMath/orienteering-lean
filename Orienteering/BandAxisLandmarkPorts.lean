import Orienteering.BandAxisLandmarkFronts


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


def makeCuts (c : Config) (I : Instance V) (a : V) (R : Rat) :=
  let gs := landmarkGuesses I c.k
  let z := collect (fun x => collect (fun y =>
    collect (byGuess c I a x y R) gs.out) I.vertices) I.vertices
  charged gs.work z

def cutsRate (c : Config) (N : Nat) :=
  guessWork c.k N+repeated N (repeated N (repeated (Landmarks.guessCount N c.k)
    (guessedWork c N)))+4

theorem cuts_spec (c : Config) (I : Instance V) (a : V) (R : Rat) :
    (makeCuts c I a R).out = c.cutStates I a R ∧
    Fits (makeCuts c I a R) (cutsRate c I.vertices.length) := by
  have h := guess_spec I c.k
  simp only [makeCuts,h.1]
  refine ⟨?_,charge_le h.2.work (fits_collect (Nat.le_refl _) (fun x _ =>
    fits_collect (Nat.le_refl _) (fun y _ =>
      fits_collect (Landmarks.guesses_bound I c.k) (fun g _ => by_guess_le c I a x y R g))))⟩
  simp only [charged,collect_out,by_guess_eq,Config.cutStates]

theorem cuts_rate_poly (c : Config) : Poly (cutsRate c) :=
  let h := repeated_poly (Config.guess_poly c.k) (guessed_poly c)
  ((guess_work_poly c.k).plus (repeated_poly input (repeated_poly input h))).plus (constant 4)

def largePorts (c : Config) (I : Instance V) (a : V) (R : Rat) :=
  let x := makeCuts c I a R
  let y := Fields.ports I a R (extent I R) (stepSize I R) (times I.vertices.length)
  joinRows x y

def largePortWork (c : Config) (N : Nat) :=
  appendCost (cutsRate c N) (Fields.portCost N + portsBound N (times N))

theorem large_ports_spec (c : Config) (I : Instance V) (a b : V) (R : Rat) :
    (largePorts c I a R).out = (c.draft I a b R).extraPorts ∧
      Fits (largePorts c I a R) (largePortWork c I.vertices.length) := by
  have u := cuts_spec c I a R
  refine ⟨?_,join_le u.2 ⟨Nat.le_trans (Fields.ports_le ..) (Nat.le_add_right ..),?_⟩⟩
  · simp only [largePorts,joinRows,u.1,Fields.ports_eq]
    rfl
  rw [Fields.ports_eq]
  exact Nat.le_trans (ports_count ..) (Nat.le_add_left ..)

theorem large_port_poly (c : Config) : Poly (largePortWork c) :=
  let p := input.times (input.times (Loops.flag_poly.times Poly.square))
  append_poly (cuts_rate_poly c) (Fields.portCost_poly.plus p)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
