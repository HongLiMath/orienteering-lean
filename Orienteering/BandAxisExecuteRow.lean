import Orienteering.BandAxisDemandSizes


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


/-- The two passes after the first one process the requests that were
kept and missed, respectively. Both start with the same occupied edges.
The last pass starts afresh. -/
def runLedgers (I : Instance V) (d : Landmark.Settings V) (u v : V)
    (qs : Pairs V) (k : Nat) :=
  let N := I.vertices.length
  let L := historyCap k N
  let recd := Meter.evaluate I d.fixed d.price
  let bs := Landmark.table I d.zone recd.out.periods
  let log := logEdges I d true bs L [] qs
  let ts := Landmark.hits log.out
  let H := arcs ts
  let l := logEdges I d false bs L H (Landmark.served ts)
  let a := logEdges I d false bs L H (Landmark.misses log.out)
  let full := logEdges I d false bs L [] qs
  let first := Landmark.paired ts (Landmark.hits l.out)
  let other := Landmark.tour u v (Landmark.insertTrips log.out (Landmark.hits a.out))
  let out := (Landmark.choose I bs first other,Landmark.tour u v (Landmark.hits full.out))
  let cnt := log.out.length+(l.out.length+a.out.length)+full.out.length
  let extra := 8*sweepCost N (L+k+1)
  (⟨(out,cnt),recd.work+log.work+l.work+a.work+full.work+extra⟩ : Result _)

def doRow (I : Instance V) (d : Landmark.Settings V) (u v : V) (ys : List V) (k : Nat) :=
  runLedgers I (Landmark.mark d (route u v ys)) u v (Landmark.requests u v ys) k

theorem row_eq (I : Instance V) (d : Landmark.Settings V) (u v : V) (ys : List V) (k : Nat) :
    (doRow I d u v ys k).out = Landmark.execute I d u v ys := by
  have bk (s : Landmark.Settings V) :
      Landmark.table I s.zone (run I s.fixed s.price).periods = s.blocks I := rfl
  simp only [doRow,runLedgers,Meter.evaluate_eq,bk,log_eq,Landmark.execute]

def ledgersWork (k N : Nat) :=
  let L := historyCap k N
  let h := logRate N L k
  Meter.limit N+h+h+h+h+8*sweepCost N (L+k+1)

theorem ledgers_poly (k : Nat) : Poly (ledgersWork k) :=
  let t := history_cap_poly k
  let h := log_poly t (constant k)
  let e := (constant 8).times (sweep_cost_poly ((t.plus (constant k)).plus (constant 1)))
  ((((Meter.limit_poly.plus h).plus h).plus h).plus h).plus e

theorem ledgers_le (ok : Prices d₁ I.vertices.length) (u v : V) (len : qs.length ≤ k) :
    (runLedgers I d₁ u v qs k).work ≤ ledgersWork k I.vertices.length := by
  let N := I.vertices.length
  let L := historyCap k N
  let bs := d₁.blocks I
  have w := pass_size I d₁ L len
  have start : ([] : Pairs V).length+qs.length*N ≤ L := by
    rw [List.length_nil,Nat.zero_add]
    exact Nat.le_trans (Nat.mul_le_mul_right N len) (Nat.le_add_right ..)
  have a := bounded_log ok true bs start len
  have l := bounded_log ok false bs (Nat.add_le_add w.2.2 (Nat.mul_le_mul_right N w.1)) w.1
  have b := bounded_log ok false bs (Nat.add_le_add w.2.2 (Nat.mul_le_mul_right N w.2.1)) w.2.1
  have y := bounded_log ok false bs start len
  simp only [runLedgers,Meter.evaluate_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Meter.evaluate_bound I d₁.fixed ok.lo) a) l) b) y) _

theorem row_le (ok : Prices d₁ I.vertices.length) (u v : V)
    (len : ys.length+1 ≤ k) :
    (doRow I d₁ u v ys k).work ≤ ledgersWork k I.vertices.length := by
  exact ledgers_le (d₁ := Landmark.mark d₁ (route u v ys))
    ⟨ok.size,ok.precision,ok.lo⟩ u v (qs := Landmark.requests u v ys)
      (by rw [Landmark.req_count]; exact len)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
