import Orienteering.BandAxisJoinBranches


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


/-- The second network also uses the common reward interpolation code.
Its single gap contains no window. Thus the list of path changes starts
empty, while the endpoint and forest computations are still necessary. -/
def plainRows (I : Instance V) (A : V → Bool) (x y : V) (g η : Rat) (m : Nat)
    (steps : List (Rat × Rat)) :=
  collect (fun p => useMotion I A (plainPlan x y) (bareScheme g)
    p.1 p.2 η 64 m ⟨[],[],[]⟩) steps

theorem plain_rows_eq (I : Instance V) (A : V → Bool) (x y : V) (g η limit : Rat)
    (m n k : Nat) (js : List Job) :
    (plainRows I A x y g η m (neighbors (grid js limit η m))).out =
      whole I A (plainPlan x y) (bareScheme g) η limit m n k js (plainLayout x y) := by
  rw [plainRows,collect_out,whole]
  apply congrArg (fun f => List.flatMap f (neighbors (grid js limit η m)))
  funext p
  exact use_motion_eq I A (plainPlan x y) (bareScheme g) p.1 p.2 η limit 64 m n k (plainLayout x y)

def plainRate (N m K : Nat) := repeated K (useRate N 1 0 64 m 1 4)

theorem plain_rows_le (I : Instance V) (A : V → Bool) (x y : V) (g : Rat)
    (num : (neighbors (grid js limit η m)).length ≤ K) :
    Fits (plainRows I A x y g η m (neighbors (grid js limit η m)))
      (plainRate I.vertices.length m K) := by
  have cb : PlanSize (plainPlan x y) 1 := ⟨Nat.zero_le _,Nat.le_refl _,Nat.le_refl _⟩
  have sz : SmallMotion (⟨[],[],[]⟩ : Motion V) 0 :=
    ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,fun _ h => False.elim (List.not_mem_nil h)⟩
  apply fits_collect num
  rintro ⟨l,r⟩ mem
  have ord := ordered_gap (top_nonnegative limit js) (neighbor_pair.mp mem)
  exact use_motion_le I A (bareScheme g) ord.low (Rat.le_trans ord.low ord.order) cb sz η 64 m

theorem plain_rate_poly {a b : Nat → Nat} (x : Poly a) (y : Poly b) :
    Poly fun N => plainRate N (a N) (b N) :=
  repeated_poly y (use_poly (constant 1) (constant 0) (constant 64) x 1 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
