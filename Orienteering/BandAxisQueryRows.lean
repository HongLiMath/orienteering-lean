import Orienteering.BandAxisQueryPair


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


def rawRows (c : Parameters) (u : Query V) (limit η : Rat) (m : Nat)
    (steps : List (Rat × Rat)) :=
  collect (runPair c u limit η m) steps

omit [DecidableEq V] in
theorem raw_eq (c : Parameters) (u : Query V) (limit η : Rat) (m : Nat) (js : List Job) :
    (rawRows c u limit η m (neighbors (grid js limit η m))).out =
      @Loops.whole u.task.U u.task.eq u.task.data u.task.keep u.plan u.scheme η limit m
        u.n u.precision js u.layout := by
  simp only [rawRows,collect_out,run_pair_eq,Loops.whole]

def rawRate (c : Parameters) (N : Nat) :=
  repeated (gridCount (order c N)) (pairBudget c N)

omit [DecidableEq V] in
theorem raw_le (h : Shape c N u) (empty : u.plan.H = []) (depth : depthOf u.layout ≤ c.M)
    (num : (neighbors (grid js limit η (countAt c N))).length ≤ gridCount (order c N)) :
    Fits (rawRows c u limit η (countAt c N) (neighbors (grid js limit η (countAt c N))))
      (rawRate c N) := by
  apply fits_collect num
  rintro ⟨l,r⟩ mem
  have z := ordered_gap (top_nonnegative limit js) (neighbor_pair.mp mem)
  exact run_pair_le h empty depth z.low (Rat.le_trans z.low z.order) _ _

theorem raw_rate_poly (c : Parameters) : Poly (rawRate c) :=
  repeated_poly (composed grid_poly (order_poly c)) (pair_budget_poly c)

/-- Restore names in the original instance, including the final
removal of the first vertex. A restore lookup can scan the local table. -/
def lowerRow (u : Query V) (e : DP.Arc u.task.U) :=
  (⟨submit u.i u.j u.tip u.restore e,
    12*(u.task.data.vertices.length+1)*(e.emit.length+1)⟩ : Result _)

def sendRows (c : Parameters) (u : Query V) (limit η : Rat) (m : Nat)
    (steps : List (Rat × Rat)) :=
  let a := rawRows c u limit η m steps
  charged a.work (Meter.walk (lowerRow u) a.out)

omit [DecidableEq V] in
theorem send_rows_eq (c : Parameters) (u : Query V) (limit η : Rat) (m : Nat)
    (js : List Job) :
    (sendRows c u limit η m (neighbors (grid js limit η m))).out =
      u.emit js limit η m := by
  simp only [sendRows,charged,walk_out,raw_eq,lowerRow,Query.emit]

def sendRate (c : Parameters) (N : Nat) :=
  rawRate c N+counted (rawRate c N) (12*(N+1)*(traceCap c N+1))+4

omit [DecidableEq V] in
theorem send_rows_le (h : Shape c N u) (empty : u.plan.H = []) (depth : depthOf u.layout ≤ c.M)
    (num : (neighbors (grid js limit η (countAt c N))).length ≤ gridCount (order c N)) :
    Fits (sendRows c u limit η (countAt c N) (neighbors (grid js limit η (countAt c N))))
      (sendRate c N) := by
  have a := raw_le h empty depth num
  refine charge_le a.work (mapped a.size (fun e mem => ?_))
  rw [raw_eq] at mem
  have le := emit_bound h js limit η e mem
  simp only [lowerRow,h.size]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ le)

theorem send_rate_poly (c : Parameters) : Poly (sendRate c) :=
  let a := raw_rate_poly c
  let k := ((constant 12).times Poly.succ).times ((trace_poly c).plus (constant 1))
  (a.plus (counted_poly a k)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
