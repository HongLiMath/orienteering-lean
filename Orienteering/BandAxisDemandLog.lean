import Orienteering.BandAxisOneDemand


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


/-- Price one traversal of the block list, including rebuilding the
masks, inspecting the old arcs and evaluating the new path. -/
def sweepCost (N j : Nat) :=
  128*(frameRoom N + 3*N + 1)*(N+1)*(N+j+1)*(N+j+1)

theorem sweep_cost_poly {f : Nat → Nat} (p : Poly f) :
    Poly fun N => sweepCost N (f N) :=
  let r := (constant 3).times input
  let a := ((r.times input).plus r).plus (constant 1)
  let d := (input.plus p).plus (constant 1)
  ((((constant 128).times a).times Poly.succ).times d).times d

def vetCost (L : Nat) := 64*(L+1)

def logEdges (I : Instance V) (d : Landmark.Settings V) (cheap : Bool)
    (bs : List (Discount.Block V)) (L : Nat) : Pairs V → Pairs V → Result (List (Landmark.Entry V))
  | _, [] => ⟨[],1⟩
  | es, e::qs =>
    let t := attemptEdge I d es e (vetCost L)
    let fee := t.work+sweepCost I.vertices.length L
    if !cheap || decide (6*Landmark.bill I bs es t.out ≤ metric I e) then
      let v := logEdges I d cheap bs L (es++t.out) qs
      ⟨(e,some ⟨e.1,e.2,t.out⟩)::v.out,fee+v.work⟩
    else
      let v := logEdges I d cheap bs L es qs
      ⟨(e,none)::v.out,fee+v.work⟩

theorem log_eq (I : Instance V) (d : Landmark.Settings V) (cheap : Bool) (L : Nat)
    (es qs : Pairs V) :
    (logEdges I d cheap (d.blocks I) L es qs).out = Landmark.ledger I d cheap es qs := by
  induction qs generalizing es with
  | nil => rfl
  | cons e qs ih =>
    rw [logEdges,Landmark.ledger]
    simp only [attempt_eq,Landmark.keep]
    split <;> simp only [ih]

def logRate (N L k : Nat) :=
  k*(attemptWork N (vetCost L)+sweepCost N L)+1

theorem log_le (ok : Prices d₁ I.vertices.length) (cheap : Bool)
    (bs : List (Discount.Block V)) (L : Nat) (es qs : Pairs V)
    (cap : es.length + qs.length*I.vertices.length ≤ L) :
    (logEdges I d₁ cheap bs L es qs).work ≤ logRate I.vertices.length L qs.length := by
  induction qs generalizing es with
  | nil => simp [logEdges,logRate]
  | cons e qs ih =>
    have h := trial_size I d₁ es e
    have a := attempt_le ok es e (vetCost L)
    rw [List.length_cons,Nat.succ_mul] at cap
    rw [logEdges,List.length_cons,logRate,Nat.succ_mul,Nat.add_comm (_*_),
      Nat.add_assoc]
    dsimp only
    split
    · refine Nat.add_le_add (Nat.add_le_add_right a _) (ih _ ?_)
      rw [List.length_append,attempt_eq]; omega
    exact Nat.add_le_add (Nat.add_le_add_right a _) (ih _ (by omega))

theorem log_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => logRate N (f N) (g N) :=
  let a := attempt_poly ((constant 64).times (p.plus (constant 1)))
  (q.times (a.plus (sweep_cost_poly p))).plus (constant 1)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
