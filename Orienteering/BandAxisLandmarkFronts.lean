import Orienteering.BandAxisLargeBoard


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


/-- The cost of a lookup in a screened instance allows a scan of
all the retained centers and all the marks, and of the original keys. -/
def screenCost (c : Config) (N : Nat) := 256*(N+418+(2*c.k+1)+1)

theorem screen_cost_poly (c : Config) : Poly (screenCost c) :=
  (constant 256).times (((input.plus (constant 418)).plus (constant _)).plus (constant 1))

omit [DecidableEq V] in
theorem guess_lengths (mem : guess ∈ Landmarks.guesses I cnf.k) :
    guess.points.length ≤ 418 ∧ guess.marks.length ≤ 2*cnf.k+1 :=
  ⟨Landmark.word_length (Landmarks.guessed.mp mem).1,Landmark.word_length (Landmarks.guessed.mp mem).2⟩

def byGuess (c : Config) (I : Instance V) (a x y : V) (R : Rat) (w : Landmarks.Guess V) :=
  let n := I.vertices.length
  let f := Fields.catalog (w.interior c I a x y R) (w.taskOf c x y).activeSet
    (w.coreJobs c I a x y R) (extent I c.width) (c.step n) (c.ticks n)
  charged (screenCost c n*(f.work+64)) (collect (Fields.gridFronts I a R) f.out)

def guessedWork (c : Config) (N : Nat) :=
  let m := c.ticks N
  let cat := Fields.catalogCost N m (tableSize N m)
  screenCost c N*(cat+64)+repeated (flagBound N m) (Fields.frontCost N+N*N)+4

theorem by_guess_eq (c : Config) (I : Instance V) (a x y : V) (R : Rat)
    (w : Landmarks.Guess V) :
    (byGuess c I a x y R w).out = (w.flags c I a x y R).flatMap fun f =>
      I.vertices.flatMap fun i => I.vertices.map fun j => Port.mk j (Cuts.front I a R f i j) := by
  simp only [byGuess,charged,Fields.catalog_eq,collect_out,Fields.gridFronts,Landmarks.Guess.flags]

theorem by_guess_le (c : Config) (I : Instance V) (a x y : V) (R : Rat)
    (w : Landmarks.Guess V) :
    Fits (byGuess c I a x y R w) (guessedWork c I.vertices.length) := by
  let n := I.vertices.length
  have f := Fields.catalog_le (w.interior c I a x y R) (w.taskOf c x y).activeSet
    (w.job_count c I a x y R (c.ticks n)) (extent I c.width) (c.step n)
  simp only [byGuess,Fields.catalog_eq]
  refine charge_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right f _))
    (fits_collect (w.flag_count c I a x y R) (fun v _ => ?_))
  refine ⟨Nat.le_add_right ..,Nat.le_trans ?_ (Nat.le_add_left ..)⟩
  exact flat_bound (fun _ _ => Nat.le_of_eq (List.length_map _))

theorem guessed_poly (c : Config) : Poly (guessedWork c) := by
  have t := (input.plus c.ticks_poly).plus (constant 2)
  have f : Poly (fun n => flagBound n (c.ticks n)) :=
    ((constant 2).times (composed grid_poly t)).times ((c.ticks_poly.plus (constant 1)).times input)
  have y := (screen_cost_poly c).times ((Fields.catalog_poly c.ticks_poly t).plus (constant 64))
  exact (y.plus (repeated_poly f (Fields.front_poly.plus Poly.square))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
