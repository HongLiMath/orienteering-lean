import Orienteering.BandAxisSortTrips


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


def shiftTrips (I : Instance V) (fs : List (Frame V)) (anc : List V)
    (ts : List (Trip V)) (anc' : List V) (us : List (Trip V)) (k : Nat) :=
  let l := drawAddition I fs anc (arcs ts) anc' us k
  let r := drawAddition I fs anc' (arcs us) anc ts k
  let x := arcs ts
  let y := arcs us
  joinRows (joinRows l ⟨[(x++y,y++x)],16*(k+1)⟩) r

theorem shift_trips_eq (I : Instance V) (fs : List (Frame V)) (anc : List V)
    (ts : List (Trip V)) (anc' : List V) (us : List (Trip V)) (k : Nat) :
    (shiftTrips I fs anc ts anc' us k).out = Landmark.swap I fs anc ts anc' us := by
  simp only [shiftTrips,joinRows,addition_eq,Landmark.swap]

def shiftTripsRate (N k : Nat) :=
  let a := additionRate N k
  appendCost (appendCost a (16*(k+1))) a

theorem shift_trips_le (I : Instance V) (fs : List (Frame V)) (anc anc' : List V)
    (sz : bulk ts+bulk us ≤ k) :
    Fits (shiftTrips I fs anc ts anc' us k) (shiftTripsRate I.vertices.length k) := by
  unfold bulk at sz
  refine join_le (join_le (addition_le I fs anc anc' ?_) ⟨Nat.le_refl _,?_⟩)
    (addition_le I fs anc' anc ?_)
  · unfold bulk; omega
  · change 1 ≤ 16*(k+1); omega
  unfold bulk; omega

theorem shift_trips_poly {p : Nat → Nat} (a : Poly p) :
    Poly fun N => shiftTripsRate N (p N) :=
  let u := addition_poly a
  append_poly (append_poly u ((constant 16).times (a.plus (constant 1)))) u

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
