import Orienteering.BandAxisLandmarkPorts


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


/-- The entry that was tried might not satisfy any of the geometric
hypotheses in the comparison proof. Simplifying the returned path is
enough for the size estimate, even in that case. -/
theorem trial_size (I : Instance V) (d : Landmark.Settings V) (es : Pairs V) (e : V × V) :
    (Landmark.trial I d es e).length ≤ I.vertices.length := by
  unfold Landmark.trial Zone.route
  dsimp only
  generalize Discount.flow I _ _ _ _ _ _ = z
  obtain ⟨n,p⟩ := pairs_size I z [e]
  refine Nat.le_trans (flat_bound p) ?_
  rw [n,List.length_cons,List.length_nil,Nat.one_mul]
  exact Nat.le_refl _

structure Prices (d : Landmark.Settings V) (N : Nat) : Prop where
  size : d.count = N+1
  precision : d.precision = Landmark.rate N
  lo : 0 ≤ d.price

def attemptEdge (I : Instance V) (d : Landmark.Settings V) (es : Pairs V)
    (e : V × V) (j : Nat) :=
  let z := zoneRun I d.fixed d.price d.radius (Landmark.reduce d.zone es)
    [e] d.count 1 d.precision j
  (⟨arcs z.out,z.work+8*(I.vertices.length+1)⟩ : Result _)

theorem attempt_eq (I : Instance V) (d : Landmark.Settings V) (es : Pairs V) (e : V × V) (j : Nat) :
    (attemptEdge I d es e j).out = Landmark.trial I d es e := by
  simp only [attemptEdge,zone_eq,Landmark.trial]

def attemptWork (N j : Nat) := zoneWork N (N+1) 1 (Landmark.rate N) j + 8*(N+1)

theorem attempt_le (ok : Prices d₁ I.vertices.length) (es : Pairs V) (e : V × V) (j : Nat) :
    (attemptEdge I d₁ es e j).work ≤ attemptWork I.vertices.length j := by
  simp only [attemptEdge,ok.size,ok.precision]
  exact Nat.add_le_add_right (zone_le d₁.fixed ok.lo d₁.radius (Landmark.reduce d₁.zone es)
    (I := I) (Nat.le_succ _) (qs := [e]) (Nat.le_refl _) _ _) _

theorem landmark_rate_poly : Poly Landmark.rate :=
  (Poly.succ.times Poly.succ).times ((constant 12).times Poly.succ)

theorem attempt_poly {f : Nat → Nat} (p : Poly f) : Poly fun N => attemptWork N (f N) :=
  (zone_poly Poly.succ (constant 1) landmark_rate_poly p).plus ((constant 8).times Poly.succ)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
