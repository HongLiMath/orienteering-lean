import Orienteering.BandAxisCutTrips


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


def clipRoom (h k : Nat) := 4*h+k+2

def clip (I : Instance V) (fs : List (Frame V)) (f : Landmark.Proposal V)
    (B : Rat) (h k : Nat) (all : Bool) :=
  let bs := Landmark.clear f.anchors (increments fs)
  let y := cutTrips I bs B (clipRoom h k) all (arcs f.trips).length f.trips
  (⟨y.out,y.work+sweepCost I.vertices.length (clipRoom h k)⟩ : Result _)

def clipRate (N h k : Nat) :=
  let a := sweepCost N (clipRoom h k)
  h*a+1+a

theorem clip_le (I : Instance V) (fs : List (Frame V)) (u : Landmark.units f₂ ≤ h)
    (B : Rat) (k : Nat) (all : Bool) :
    (clip I fs f₂ B h k all).work ≤ clipRate I.vertices.length h k := by
  unfold Landmark.units at u
  have t : bulk f₂.trips + 3*(arcs f₂.trips).length ≤ clipRoom h k := by
    unfold bulk clipRoom; omega
  have le : (arcs f₂.trips).length ≤ h := by omega
  exact Nat.add_le_add_right (Nat.le_trans (cut_trip_le I _ B all t)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) 1)) _

theorem clip_room_poly {p : Nat → Nat} (a : Poly p) (k : Nat) :
    Poly fun N => clipRoom (p N) k :=
  (((constant 4).times a).plus (constant k)).plus (constant 2)

theorem clip_poly {p : Nat → Nat} (a : Poly p) (k : Nat) :
    Poly fun N => clipRate N (p N) k :=
  let b := sweep_cost_poly (clip_room_poly a k)
  ((a.times b).plus (constant 1)).plus b

def auditedShort (I : Instance V) (d : Landmark.Settings V) (f : Landmark.Proposal V)
    (B : Rat) (h k : Nat) :=
  let z := Meter.evaluate I d.fixed d.price
  let t := clip I z.out.periods f B h k false
  (⟨t.out,z.work+t.work⟩ : Result _)

theorem audited_short_eq (I : Instance V) (d : Landmark.Settings V) (f : Landmark.Proposal V)
    (B : Rat) (h k : Nat) :
    (auditedShort I d f B h k).out = Landmark.short I d B f := by
  simp only [auditedShort,Meter.evaluate_eq,clip,cut_one,Landmark.short,Landmark.Settings.frames]

theorem audited_short_le (I : Instance V) (lo : 0 ≤ d₁.price) (u : Landmark.units f₂ ≤ h)
    (B : Rat) (k : Nat) :
    (auditedShort I d₁ f₂ B h k).work ≤
      Meter.limit I.vertices.length + clipRate I.vertices.length h k :=
  Nat.add_le_add (Meter.evaluate_bound I d₁.fixed lo) (clip_le I _ u B k false)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
