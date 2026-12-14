import Orienteering.BandAxisLandmarkMenu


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


/-- One split creates at most one extra trip and two connector arcs.
The bound uses the original number of arcs as fuel. The first mode
keeps all pieces and the second stops at the first profitable one. -/
def cutTrips (I : Instance V) (bs : List (Discount.Block V)) (B : Rat) (k : Nat)
    (all : Bool) : Nat → List (Trip V) → Result (List (Trip V))
  | 0, ts => ⟨if all then ts else [],1⟩
  | n+1, ts =>
    let fee := sweepCost I.vertices.length k
    if B ≤ total (metric I) (arcs ts) then
      let p := Landmark.chop I B ts
      if !all && decide (B ≤ 5000*Landmark.profit I bs (arcs p.1)) then ⟨p.1,fee⟩
      else
        let y := cutTrips I bs B k all n p.2
        ⟨if all then p.1++y.out else y.out,fee+y.work⟩
    else ⟨if all || decide (0 ≤ Landmark.profit I bs (arcs ts)) then ts else [],fee⟩

omit [DecidableEq V] in
theorem cut_all (I : Instance V) (bs : List (Discount.Block V)) (B : Rat) (k n : Nat)
    (ts : List (Trip V)) :
    (cutTrips I bs B k true n ts).out = Landmark.pieces I B n ts := by
  induction n generalizing ts with
  | zero => rfl
  | succ n ih =>
    rw [cutTrips,Landmark.pieces]
    split <;> simp [ih]

omit [DecidableEq V] in
theorem cut_one (I : Instance V) (bs : List (Discount.Block V)) (B : Rat) (k n : Nat)
    (ts : List (Trip V)) :
    (cutTrips I bs B k false n ts).out = Landmark.firstGood I bs B n ts := by
  induction n generalizing ts with
  | zero => rfl
  | succ n ih =>
    rw [cutTrips,Landmark.firstGood]
    split <;> simp [ih] <;> split <;> simp

def bulk (ts : List (Trip V)) := ts.length+(arcs ts).length

omit [DecidableEq V] in
theorem cut_trip_le (I : Instance V) (bs : List (Discount.Block V)) (B : Rat) (all : Bool)
    (h : bulk ts+3*n ≤ k) :
    (cutTrips I bs B k all n ts).work ≤ n*sweepCost I.vertices.length k+1 := by
  induction n generalizing ts with
  | zero => simp [cutTrips]
  | succ n ih =>
    have z := Landmark.chop_count I B ts
    have s : bulk (Landmark.chop I B ts).2+3*n ≤ k := by unfold bulk at h ⊢; omega
    have t := ih s
    rw [cutTrips,Nat.succ_mul]
    dsimp only
    split
    · split <;> dsimp only <;> omega
    dsimp only
    omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
