import Orienteering.BandAxisExecuteRow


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


def rowChoices (I : Instance V) (d : Landmark.Settings V) (u v : V)
    (w : Rat) (n k : Nat) (ys : List V) :=
  let pins := route u v ys
  let s := Landmark.setting I d u w pins
  let N := I.vertices.length
  let f := doRow I (Landmark.localize I d u w) u v ys k
  let r := Meter.evaluate I s.fixed s.price
  let best := Landmark.better I r.out.periods pins u f.out.1
  let z := closeRings I s.fixed s.price (100*w) (Landmark.ball I u w) n (vetCost k)
  let a := Meter.walk (fun ts => ⟨(ys,Landmark.Proposal.mk pins ts),4⟩) z.out
  let price := f.work+r.work+z.work+a.work+4*sweepCost N (historyCap k N+k+2)
  (⟨(ys,best)::a.out,price⟩ : Result _)

theorem row_choices_eq (I : Instance V) (d : Landmark.Settings V) (u v : V)
    (w : Rat) (n k : Nat) (ys : List V) :
    (rowChoices I d u v w n k ys).out = Landmark.options I d u v w n
      (ys,Landmark.execute I (Landmark.localize I d u w) u v ys) := by
  simp only [rowChoices,Meter.evaluate_eq,row_eq,close_eq,Meter.walk_out,
    Landmark.options,Landmark.proposals,Landmark.Settings.frames,List.map_cons,List.map_map,
    Function.comp_def]

def choicesRate (n k N : Nat) :=
  let q := (Reserve.choices N)^n
  ledgersWork k N+Meter.limit N+closeCost N (vetCost k) n+counted q 4+
    4*sweepCost N (historyCap k N+k+2)+(q+1)

theorem row_choices_le (ok : Prices d₁ I.vertices.length) (u v : V) (w : Rat)
    (n : Nat) (len : ys.length+1 ≤ k) :
    Fits (rowChoices I d₁ u v w n k ys) (choicesRate n k I.vertices.length) := by
  let s := Landmark.setting I d₁ u w (route u v ys)
  have a := row_le (d₁ := Landmark.localize I d₁ u w)
    (I := I) ⟨ok.size,ok.precision,ok.lo⟩ u v len
  have r := Meter.evaluate_bound I s.fixed (show 0 ≤ s.price from ok.lo)
  have q := Loops.catalog_size I s.fixed (show 0 ≤ s.price from ok.lo)
    (100*w) (Landmark.ball I u w) n
  have c := close_le I s.fixed (show 0 ≤ s.price from ok.lo)
    (100*w) (Landmark.ball I u w) n (vetCost k)
  simp only [rowChoices,close_eq]
  refine ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add a r) c) (mapped (f := fun ts => ⟨(ys,Landmark.Proposal.mk (route u v ys) ts),4⟩)
        q (fun _ _ => Nat.le_refl _)).work) _)
    (Nat.le_add_right ..),?_⟩
  rw [List.length_cons,Meter.walk_out,List.length_map]
  exact Nat.le_trans (Nat.succ_le_succ q) (Nat.le_add_left ..)

theorem choices_rate_poly (n k : Nat) : Poly (choicesRate n k) :=
  let q := Reserve.fixed_power n
  let a := (ledgers_poly k).plus Meter.limit_poly
  let b := (a.plus (close_poly (constant (vetCost k)) n)).plus (counted_poly q (constant 4))
  let h := ((history_cap_poly k).plus (constant k)).plus (constant 2)
  (b.plus ((constant 4).times (sweep_cost_poly h))).plus (q.plus (constant 1))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
