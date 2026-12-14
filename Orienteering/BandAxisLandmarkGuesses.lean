import Orienteering.BandAxisPlainTable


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


open Carve.Band.Boundary.Generate

/-- The two lists of guessed vertices are generated once. Each guess
stores references to them, including guesses which fail the later tests. -/
def landmarkGuesses (I : Instance V) (k : Nat) :=
  let ps := enumerate I.vertices 418
  let ts := enumerate I.vertices (2*k+1)
  let z := collect (fun u => collect (fun v => collect (fun p =>
    Meter.walk (fun marks => ⟨(⟨u,v,p,marks⟩ : Series.Landmarks.Guess V),6⟩) ts.out)
      ps.out) I.vertices) I.vertices
  charged (ps.work+ts.work+6) z

def guessWork (k N : Nat) :=
  wordCost N 418 + wordCost N (2*k+1)+6+
  repeated N (repeated N (repeated (Refine.listBound N 418)
    (counted (Refine.listBound N (2*k+1)) 6)))+4

omit [DecidableEq V] in
theorem guess_spec (I : Instance V) (k : Nat) :
    (landmarkGuesses I k).out = Landmarks.guesses I k ∧
    Fits (landmarkGuesses I k) (guessWork k I.vertices.length) := by
  have a := enumerate_eq I.vertices 418
  have b := enumerate_eq I.vertices (2*k+1)
  simp only [landmarkGuesses,a.1,b.1]
  refine ⟨?_,charge_le (Nat.add_le_add_right (Nat.add_le_add a.2 b.2) 6)
    (fits_collect (Nat.le_refl _) (fun _ _ => fits_collect (Nat.le_refl _) (fun _ _ =>
      fits_collect (Refine.words_size ..) (fun _ _ => mapped (Refine.words_size ..)
        (fun _ _ => Nat.le_refl _)))))⟩
  simp only [charged,collect_out,walk_out,Landmarks.guesses,Refine.landmarks]

theorem guess_work_poly (k : Nat) : Poly (guessWork k) :=
  let x := (word_poly input 418).plus (word_poly input (2*k+1))
  let y := counted_poly (Refine.list_poly input (2*k+1)) (constant 6)
  let z := repeated_poly (Refine.list_poly input 418) y
  ((x.plus (constant 6)).plus (repeated_poly input (repeated_poly input z))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
