import Orienteering.BandAxisTaskMoves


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


/-- Two entry lists are shared by all comparisons at one price pair.
The path changes use the left forest. Every final entry at the right
price is then used for the change of forests. -/
def taskPair (I : Instance V) (t : Landmarks.Task V) (η : Rat)
    (h j m : Nat) (v : Rat × Rat) :=
  let a := makeEntries I t v.1
  let b := makeEntries I t v.2
  let x := Meter.evaluate I t.activeSet v.1
  let y := Meter.evaluate I t.activeSet v.2
  let p := entryEnds I t v.1 h j a.out
  let q := entryEnds I t v.2 h j b.out
  let s := offerTransits I t v.1 v.2 h j x.out a.out b.out
  let z := entryReturns I t v.2 η h j m x.out y.out b.out
  charged (a.work+b.work+x.work+y.work+20) (joinRows (joinRows p q) (joinRows s z))

theorem task_pair_eq (I : Instance V) (t : Landmarks.Task V) (η : Rat)
    (h j m : Nat) (v : Rat × Rat) :
    (taskPair I t η h j m v).out = t.candidates I v.1 v.2 η m := by
  simp only [taskPair,charged,joinRows,make_entries_eq,Meter.evaluate_eq,entry_ends_eq,
    offer_transits_eq,entry_returns_eq]
  rfl

def taskPairCost (n k N h j m : Nat) :=
  let u := entriesCost n k N
  let p := endsRate N h k j
  let z := appendCost (transitOffersCost N h k j) (returnsRate N h k j m)
  u+u+Meter.limit N+Meter.limit N+20+appendCost (appendCost p p) z+4

theorem task_pair_le (a : ListsAt I task h) (lo : 0 ≤ l) (ord : l ≤ r) (η : Rat) (j m : Nat) :
    Fits (taskPair I task η h j m (l,r))
      (taskPairCost task.pairs task.samples I.vertices.length h j m) := by
  have hi := Rat.le_trans lo ord
  have z := Nat.add_le_add (make_entries_le I task lo) (make_entries_le I task hi)
  have w := Nat.add_le_add (Nat.add_le_add z (Meter.evaluate_bound I task.activeSet lo))
    (Meter.evaluate_bound I task.activeSet hi)
  simp only [taskPair,Meter.evaluate_eq,make_entries_eq]
  exact charge_le (Nat.add_le_add_right w _) (join_le
    (join_le (entry_ends_le a lo j) (entry_ends_le a hi j))
    (join_le (offer_transits_le a lo ord j) (entry_returns_le a lo hi η j m)))

theorem task_pair_poly {p q : Nat → Nat} (a : Poly p) (b : Poly q) (n k j : Nat) :
    Poly fun N => taskPairCost n k N (p N) j (q N) :=
  let u := entries_poly n k
  let c := (((u.plus u).plus Meter.limit_poly).plus Meter.limit_poly).plus (constant 20)
  let x := ends_rate_poly a k j
  let y := append_poly (transit_offers_poly a k j) (returns_rate_poly a b k j)
  (c.plus (append_poly (append_poly x x) y)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
