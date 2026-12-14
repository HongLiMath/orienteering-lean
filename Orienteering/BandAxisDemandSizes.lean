import Orienteering.BandAxisDemandLog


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


omit [DecidableEq V] in
theorem hits_size (lg : List (Landmark.Entry V)) :
    (Landmark.hits lg).length ≤ lg.length := List.length_filterMap_le ..

omit [DecidableEq V] in
theorem missing_size (lg : List (Landmark.Entry V)) :
    (Landmark.misses lg).length ≤ lg.length := List.length_filterMap_le ..

theorem log_hits (I : Instance V) (d : Landmark.Settings V) (cheap : Bool) (L : Nat)
    (es qs : Pairs V) :
    let t := (logEdges I d cheap (d.blocks I) L es qs).out
    t.length = qs.length ∧
      (arcs (Landmark.hits t)).length ≤ qs.length*I.vertices.length := by
  simp only [log_eq,Landmark.count_ledger,Landmark.recover_hits,true_and]
  induction qs generalizing es with
  | nil => simp [arcs,Landmark.scan]
  | cons e qs ih =>
    rw [Landmark.scan,List.length_cons,Nat.succ_mul]
    split
    · rw [arcs,List.flatMap_cons,List.length_append]
      rw [Nat.add_comm (_*_)]
      exact Nat.add_le_add (trial_size ..) (ih _)
    exact Nat.le_trans (ih _) (Nat.le_add_right ..)

theorem bounded_log (ok : Prices d₁ I.vertices.length) (cheap : Bool)
    (bs : List (Discount.Block V)) (cap : es.length+qs.length*I.vertices.length ≤ U)
    (num : qs.length ≤ k) :
    (logEdges I d₁ cheap bs U es qs).work ≤ logRate I.vertices.length U k :=
  Nat.le_trans (log_le ok cheap bs U es qs cap) (Nat.add_le_add_right (Nat.mul_le_mul_right _ num) _)

def historyCap (k N : Nat) := k*N + k*N

theorem history_cap_poly (k : Nat) : Poly (historyCap k) :=
  let x := (constant k).times input
  x.plus x

theorem pass_size (I : Instance V) (d : Landmark.Settings V) (L : Nat) (len : qs.length ≤ k) :
    let t := (logEdges I d true (d.blocks I) L [] qs).out
    let ts := Landmark.hits t
    let H := arcs ts
    (Landmark.served ts).length ≤ k ∧ (Landmark.misses t).length ≤ k ∧
      H.length ≤ k*I.vertices.length := by
  intro t ts H
  have h := log_hits I d true L [] qs
  have size : t.length ≤ k := Nat.le_trans (Nat.le_of_eq h.1) len
  rw [Landmark.served,List.length_map]
  exact ⟨Nat.le_trans (hits_size _) size,Nat.le_trans (missing_size _) size,
     Nat.le_trans h.2 (Nat.mul_le_mul_right _ len)⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
