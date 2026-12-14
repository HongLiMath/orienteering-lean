import Orienteering.BandAxisEntryRoute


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


def entryEnds (I : Instance V) (t : Landmarks.Task V) (l : Rat) (h j : Nat)
    (fs : List (Landmark.Proposal V)) :=
  collect (fun f =>
    let z := entryRoute I t l h f
    charged z.work (ordinaryOffers I t.activeSet (reroute t.plan z.out) l j)) fs

theorem entry_ends_eq (I : Instance V) (t : Landmarks.Task V) (l : Rat) (h j : Nat) :
    (entryEnds I t l h j (t.entries I l)).out = t.ends I l := by
  simp only [entryEnds,collect_out,charged,ordinary_eq,entry_route_eq,Landmarks.Task.ends]

def endsRate (N h k j : Nat) :=
  repeated h (entryRouteCost N h k + ordinaryCost N (forestRoom N 1 (4*h)) j+4)

theorem entry_ends_le (a : ListsAt I task h) (lo : 0 ≤ l) (j : Nat) :
    Fits (entryEnds I task l h j (task.entries I l))
      (endsRate I.vertices.length h task.samples j) := by
  refine fits_collect (a.size lo).1 (fun f m => charge_le (entry_route_le a lo m) ?_)
  rw [entry_route_eq]
  exact end_room I task.activeSet lo a.planned (a.counted.small lo m) j

def entryReturns (I : Instance V) (t : Landmarks.Task V) (r η : Rat) (h j m : Nat)
    (u v : Growth.Record V) (fs : List (Landmark.Proposal V)) :=
  collect (fun f =>
    let z := entryRoute I t r h f
    charged z.work (returnRows I (reroute t.plan z.out) u v j η m)) fs

theorem entry_returns_eq (I : Instance V) (t : Landmarks.Task V) (l r η : Rat) (h j m : Nat) :
    (entryReturns I t r η h j m (Growth.run I t.activeSet l) (Growth.run I t.activeSet r)
      (t.entries I r)).out =
    (t.entries I r).flatMap fun f =>
      Return.table I t.activeSet (reroute t.plan (t.paths I r f)) l r η m := by
  simp only [entryReturns,collect_out,charged,return_rows_eq,entry_route_eq]

def returnsRate (N h k j m : Nat) :=
  repeated h (entryRouteCost N h k + returnRate (forestRoom N 1 (4*h)) j m+4)

theorem entry_returns_le (a : ListsAt I task h) (lo : 0 ≤ l) (hi : 0 ≤ r)
    (η : Rat) (j m : Nat) :
    Fits (entryReturns I task r η h j m (Growth.run I task.activeSet l)
      (Growth.run I task.activeSet r) (task.entries I r))
      (returnsRate I.vertices.length h task.samples j m) := by
  refine fits_collect (a.size hi).1 (fun f u => charge_le (entry_route_le a hi u) ?_)
  rw [entry_route_eq]
  have sz := room_for_table a.planned (a.counted.small hi u)
    (Growth.length_bound I task.activeSet lo) (Growth.length_bound I task.activeSet hi)
  exact return_rows_le sz.1 j η m

theorem ends_rate_poly {p : Nat → Nat} (a : Poly p) (k j : Nat) :
    Poly fun N => endsRate N (p N) k j :=
  let w := forest_room_poly (constant 1) ((constant 4).times a)
  repeated_poly a (((entry_route_poly a k).plus (ordinary_poly w (constant j))).plus (constant 4))

theorem returns_rate_poly {p q : Nat → Nat} (a : Poly p) (b : Poly q) (k j : Nat) :
    Poly fun N => returnsRate N (p N) k j (q N) :=
  let w := forest_room_poly (constant 1) ((constant 4).times a)
  repeated_poly a (((entry_route_poly a k).plus
    (return_rate_poly w (constant j) b)).plus (constant 4))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
