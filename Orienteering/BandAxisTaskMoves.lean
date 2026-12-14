import Orienteering.BandAxisEntryOffers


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


def allTransits (I : Instance V) (t : Landmarks.Task V) (l r : Rat) (h : Nat)
    (p q : List (Landmark.Proposal V)) :=
  collect (fun f => collect (runTransit I (t.jobData I l) r t.diam t.goal h
    (2*t.samples+3) f) q) p

def changesOf (I : Instance V) (t : Landmarks.Task V) (l r : Rat) :=
  Landmark.movesAt I t.fixed l r t.width t.goal t.u t.v t.marks t.pairs t.samples

theorem all_transits_eq (I : Instance V) (t : Landmarks.Task V) (l r : Rat) (h : Nat) :
    (allTransits I t l r h (t.entries I l) (t.entries I r)).out = changesOf I t l r := by
  simp only [allTransits,collect_out,run_transit_eq,changesOf,Landmark.movesAt,
    Landmarks.Task.entries,Landmarks.Task.jobData,Landmarks.Task.diam]

def transitsRate (N h k : Nat) := repeated h (repeated h (transitRate N h (2*k+3)))

theorem all_transits_le (a : ListsAt I task h) (lo : 0 ≤ l) (hi : 0 ≤ r) :
    Fits (allTransits I task l r h (task.entries I l) (task.entries I r))
      (transitsRate I.vertices.length h task.samples) :=
  fits_collect (a.size lo).1 (fun f mf => fits_collect (a.size hi).1 (fun g mg =>
    run_transit_le I (d₁ := task.jobData I l) lo hi ((a.size lo).2 f mf)
      ((a.size hi).2 g mg) task.diam task.goal _))

theorem transits_poly {p : Nat → Nat} (a : Poly p) (k : Nat) :
    Poly fun N => transitsRate N (p N) k :=
  repeated_poly a (repeated_poly a (transit_poly a (2*k+3)))

def offerTransits (I : Instance V) (t : Landmarks.Task V) (l r : Rat) (h j : Nat)
    (u : Growth.Record V) (p q : List (Landmark.Proposal V)) :=
  let z := allTransits I t l r h p q
  charged z.work (changeRows I t.plan u j z.out)

theorem offer_transits_eq (I : Instance V) (t : Landmarks.Task V) (l r : Rat) (h j : Nat) :
    (offerTransits I t l r h j (Growth.run I t.activeSet l) (t.entries I l) (t.entries I r)).out =
      Series.offers I t.activeSet t.plan l (changesOf I t l r) := by
  simp only [offerTransits,charged,change_rows_eq,all_transits_eq]

def transitOffersCost (N h k j : Nat) :=
  let a := transitsRate N h k
  a+changeRowsRate a (forestRoom N 1 (7*h)) j+4

theorem offer_transits_le (a : ListsAt I task h) (lo : 0 ≤ l) (ord : l ≤ r) (j : Nat) :
    Fits (offerTransits I task l r h j (Growth.run I task.activeSet l)
      (task.entries I l) (task.entries I r))
      (transitOffersCost I.vertices.length h task.samples j) := by
  have z := all_transits_le a lo (Rat.le_trans lo ord)
  have sz := room_for_table a.planned (es := []) (k := 7*h) (Nat.zero_le _)
    (Growth.length_bound I task.activeSet lo) (Growth.length_bound I task.activeSet lo)
  have len := z.size
  rw [all_transits_eq] at len
  refine charge_le z.work ?_
  rw [all_transits_eq]
  exact change_rows_le sz.2.1 sz.2.2 (Payload.moved a.counted lo ord) len j

theorem transit_offers_poly {p : Nat → Nat} (a : Poly p) (k j : Nat) :
    Poly fun N => transitOffersCost N (p N) k j :=
  let n := forest_room_poly (constant 1) ((constant 7).times a)
  let t := transits_poly a k
  (t.plus (change_rows_poly t n (constant j))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
