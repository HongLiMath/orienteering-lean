import Orienteering.BandAxisShiftTrips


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


def withPivot (I : Instance V) (d : Landmark.Settings V) (f : Landmark.Proposal V)
    (D B : Rat) (h k : Nat) :=
  let z := Meter.evaluate I d.fixed d.price
  let t := clip I z.out.periods f (10000*D) h k true
  let u := if 100*B ≤ Landmark.score I z.out.periods f.anchors t.out then t.out else []
  (⟨(z.out.periods,u),z.work+t.work+sweepCost I.vertices.length (clipRoom h k)⟩ : Result _)

theorem with_pivot_eq (I : Instance V) (d : Landmark.Settings V) (f : Landmark.Proposal V)
    (D B : Rat) (h k : Nat) :
    (withPivot I d f D B h k).out = (d.frames I,Landmark.pivot I d D B f) := by
  simp only [withPivot,clip,cut_all,Meter.evaluate_eq,Landmark.pivot,Landmark.reserve,
    Landmark.Settings.frames]

def runTransit (I : Instance V) (d : Landmark.Settings V) (r D B : Rat)
    (h k : Nat) (f g : Landmark.Proposal V) :=
  let a := withPivot I d f D B h k
  let x := auditedShort I d f B h k
  let y := auditedShort I {d with price:=r} g B h k
  let l := shiftTrips I a.out.1 f.anchors x.out f.anchors a.out.2 (8*h+k+2)
  let v := shiftTrips I a.out.1 g.anchors y.out f.anchors a.out.2 (8*h+k+2)
  charged (a.work+x.work+y.work+12) (joinRows l v)

theorem run_transit_eq (I : Instance V) (d : Landmark.Settings V) (r D B : Rat)
    (h k : Nat) (f g : Landmark.Proposal V) :
    (runTransit I d r D B h k f g).out = Landmark.transit I d r D B f g := by
  simp only [runTransit,charged,joinRows,with_pivot_eq,audited_short_eq,shift_trips_eq,
    Landmark.transit]

def transitRate (N h k : Nat) :=
  let a := Meter.limit N+clipRate N h k
  let b := shiftTripsRate N (8*h+k+2)
  a+sweepCost N (clipRoom h k)+a+a+12+appendCost b b+4

theorem run_transit_le (I : Instance V) (lo : 0 ≤ d₁.price) (hi : 0 ≤ r)
    (a : Landmark.units f₂ ≤ h) (b : Landmark.units f₃ ≤ h) (D B : Rat) (k : Nat) :
    Fits (runTransit I d₁ r D B h k f₂ f₃) (transitRate I.vertices.length h k) := by
  have t := Landmark.short_count I d₁ B f₂
  have u := Landmark.short_count I {d₁ with price:=r} B f₃
  have v : bulk (Landmark.pivot I d₁ D B f₂) ≤ 4*h := by
    have s := Landmark.pivot_count I d₁ D B f₂
    unfold Landmark.units at a
    unfold bulk
    omega
  have z := Meter.evaluate_bound I d₁.fixed lo
  have p := clip_le I (Meter.evaluate I d₁.fixed d₁.price).out.periods a (10000*D) k true
  have x := audited_short_le I lo a B k
  have y := audited_short_le I (d₁ := {d₁ with price:=r}) hi b B k
  simp only [runTransit,with_pivot_eq,audited_short_eq]
  refine charge_le (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add z p) _) x) y) _) (join_le
      (shift_trips_le _ _ _ _ ?_) (shift_trips_le _ _ _ _ ?_))
  all_goals unfold bulk at v ⊢; omega

theorem transit_poly {p : Nat → Nat} (a : Poly p) (k : Nat) :
    Poly fun N => transitRate N (p N) k :=
  let w := Meter.limit_poly.plus (clip_poly a k)
  let y := w.plus (sweep_cost_poly (clip_room_poly a k))
  let b := shift_trips_poly ((((constant 8).times a).plus (constant k)).plus (constant 2))
  ((((y.plus w).plus w).plus (constant 12)).plus (append_poly b b)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
