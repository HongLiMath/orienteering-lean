import Orienteering.BandAxisClipCost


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


/-- This ordering is computed by one profit comparison per trip. Its
membership in the ordering family is used only to bound the subsequent
prefix computations. Enumerating that family here could cost exponential
time since the number of trips in this branch is not fixed. -/
def sortTrips (I : Instance V) (bs : List (Discount.Block V)) (k : Nat) :
    Pairs V → List (Trip V) → Result (List (Trip V))
  | _, [] => ⟨[],1⟩
  | H, z::ts =>
    let fee := 2*sweepCost I.vertices.length k
    if Landmark.profit I bs H ≤ Landmark.profit I bs (H++z.arcs) then
      let p := sortTrips I bs k (H++z.arcs) ts
      ⟨z::p.out,p.work+fee⟩
    else
      let p := sortTrips I bs k H ts
      ⟨p.out++[z],p.work+fee⟩

omit [DecidableEq V] in
theorem sort_spec (I : Instance V) (bs : List (Discount.Block V)) (k : Nat)
    (H : Pairs V) (ts : List (Trip V)) :
    let z := sortTrips I bs k H ts
    z.out = Landmark.arrange I bs H ts ∧ z.out ∈ orders ts ∧
      z.work = 1+ts.length*(2*sweepCost I.vertices.length k) := by
  induction ts generalizing H with
  | nil => exact ⟨rfl,List.mem_singleton_self _,by simp [sortTrips]⟩
  | cons t ts ih =>
    simp only [sortTrips,Landmark.arrange,orders,List.length_cons,Nat.succ_mul ts.length]
    split
    · obtain ⟨a,b,c⟩ := ih (H++t.arcs)
      exact ⟨congrArg (List.cons t) a,List.mem_flatMap.mpr ⟨_,b,.head _⟩,
        by dsimp only; rw [c,Nat.add_assoc]⟩
    obtain ⟨a,b,c⟩ := ih H
    exact ⟨congrArg (·++[t]) a,List.mem_flatMap.mpr ⟨_,b,.tail _ (.head _)⟩,
      by dsimp only; rw [c,Nat.add_assoc]⟩

def drawAddition (I : Instance V) (fs : List (Frame V)) (anc : List V)
    (H : Pairs V) (anc' : List V) (ts : List (Trip V)) (k : Nat) :=
  let a := sortTrips I (Landmark.unpaid fs anc H anc') k [] ts
  charged (a.work+sweepCost I.vertices.length k) (fixedOrder H ts a.out)

theorem addition_eq (I : Instance V) (fs : List (Frame V)) (anc : List V)
    (H : Pairs V) (anc' : List V) (ts : List (Trip V)) (k : Nat) :
    (drawAddition I fs anc H anc' ts k).out = Landmark.addTo I fs anc H anc' ts := by
  simp only [drawAddition,charged,fixedOrder,extend_eq,(sort_spec ..).1,Landmark.addTo]

def additionRate (N k : Nat) :=
  1+k*(2*sweepCost N k)+sweepCost N k+fixedRate k k+4

theorem addition_le (I : Instance V) (fs : List (Frame V)) (anc anc' : List V)
    (sz : es.length + bulk ts ≤ k) :
    Fits (drawAddition I fs anc es anc' ts k) (additionRate I.vertices.length k) := by
  have a := sort_spec I (Landmark.unpaid fs anc es anc') k [] ts
  unfold bulk at sz
  have x : ts.length ≤ k := by omega
  have z := fixed_le (es := es) (k := k) (by omega) x a.2.1
  exact charge_le (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq a.2.2)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ x) _)) _) z

theorem addition_poly {p : Nat → Nat} (a : Poly p) : Poly fun N => additionRate N (p N) :=
  let w := sweep_cost_poly a
  let x := ((constant 1).plus (a.times ((constant 2).times w))).plus w
  let b := a.plus ((constant 2).times a)
  let z := a.plus a
  let f := (constant 16).times ((((a.plus b).plus b).plus z).plus (constant 1))
  let r := (((constant 1).plus (a.times (extend_rate_poly a))).plus f).plus (z.plus (constant 1))
  (x.plus r).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
