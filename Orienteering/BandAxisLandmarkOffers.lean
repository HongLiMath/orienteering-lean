import Orienteering.BandAxisAllGuesses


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


def assignedWalks (c : Config) (I : Instance V) (a : V) (R : Rat) (L : DP.Labels V)
    (k i j : Nat) (y : V) :=
  let x := L.vertex i
  let N := I.vertices.length
  let p := 64*(N+k+1)
  let J := copyData (localRewards I a x y R (L.past i) (L.past j)) 4 p
  let z := landWalks c J.out x y
  let out := Meter.walk (fun xs => ⟨Proposal.mk i j (.walk y xs),6⟩) z.out
  charged (p+J.work+z.work) out

def assignmentsCost (c : Config) (N k : Nat) :=
  let p := 64*(N+k+1)
  p+copyWork N 4 p+walksCost c N+counted (walksCost c N) 6+4

theorem assigned_le (wp : 0 < cnf.width) (I : Instance V) (a : V) (R : Rat)
    (L : DP.Labels V) (le : k ≤ K) (i j : Nat) (y : V) :
    Fits (assignedWalks cnf I a R L k i j y) (assignmentsCost cnf I.vertices.length K) := by
  let N := I.vertices.length
  let J := localRewards I a (L.vertex i) y R (L.past i) (L.past j)
  let p := 64*(N+k+1)
  let q := 64*(N+K+1)
  have h : p ≤ q := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add_left le _))
  have c : copyWork N 4 p ≤ copyWork N 4 q :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left N
        (Nat.add_le_add_right (Nat.add_le_add_right h 1) 2)) 1) 2) _) 4
  have b := land_walks_le wp J (L.vertex i) y
  simp only [assignedWalks,copy_eq]
  exact charge_le (Nat.add_le_add (Nat.add_le_add h (Nat.le_trans (copy_le J 4 p) c)) b.work)
    (mapped b.size (fun _ _ => Nat.le_refl 6))

theorem assignments_poly (c : Config) {f : Nat → Nat} (p : Poly f) :
    Poly fun N => assignmentsCost c N (f N) :=
  let a := (constant 64).times ((input.plus p).plus (constant 1))
  let b := walks_cost_poly c
  (((a.plus (copy_poly input (constant 4) a)).plus b).plus
    (counted_poly b (constant 6))).plus (constant 4)

def fixedOffers (c : Config) (I : Instance V) (a b : V) (R : Rat) (ports : List (Port V)) :=
  let k := ports.length+2
  let ids := List.range k
  let L := Loops.labels I a b ports
  charged (16*k) (collect (fun i => collect (fun j =>
    collect (assignedWalks c I a R L k i j) I.vertices) ids) ids)

theorem fixed_offers_eq (c : Config) (I : Instance V) (a b : V) (R : Rat) (ports : List (Port V)) :
    (fixedOffers c I a b R ports).out = c.fixedAt I a b R ports := by
  simp only [fixedOffers,charged,collect_out,assignedWalks,copy_eq,land_walks_eq,
    Meter.walk_out,Config.fixedAt]

def fixedBudget (c : Config) (N k : Nat) :=
  16*k+repeated k (repeated k (repeated N (assignmentsCost c N k)))+4

theorem fixed_offers_le (wp : 0 < cnf.width) (I : Instance V) (a b : V) (R : Rat)
    (sz : ports.length+2 ≤ k) :
    Fits (fixedOffers cnf I a b R ports) (fixedBudget cnf I.vertices.length k) := by
  have n : (List.range (ports.length+2)).length ≤ k := by rw [List.length_range]; exact sz
  exact charge_le (Nat.mul_le_mul_left _ sz) (fits_collect n (fun i _ =>
    fits_collect n (fun j _ => fits_collect (Nat.le_refl _) (fun y _ =>
      assigned_le wp I a R _ sz i j y))))

theorem fixed_budget_poly (c : Config) {f : Nat → Nat} (p : Poly f) :
    Poly fun N => fixedBudget c N (f N) :=
  let a := repeated_poly input (assignments_poly c p)
  (((constant 16).times p).plus (repeated_poly p (repeated_poly p a))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
