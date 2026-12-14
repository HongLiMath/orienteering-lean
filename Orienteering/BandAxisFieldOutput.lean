import Orienteering.BandAxisPlainTable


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


def fieldOutput (I : Instance V) (a b : V) (R : Rat) (ports : List (Port V)) :=
  let N := I.vertices.length
  let q := plainItems I a b R (extent I R) ports
  let v := usePlain q.out (extent I R) (stepSize I R) (times N) (rounds N)
  charged (q.work+256*(N+1)) v

def fieldBudget (c : Series.Landmarks.Config) (N : Nat) :=
  itemsWork N (c.portCount N+2)+256*(N+1)+plainWork N (c.localCount N) (c.tableOrder N)+4


theorem field_output (c : Series.Landmarks.Config) (I : Instance V) (a b : V) (R : Rat)
    (z : Book V)
    (hp : z.ports.length ≤ c.portCount I.vertices.length)
    (hq : z.queries = fieldQueries I a b z.ports R (extent I R) (stepSize I R))
    (hl : z.limit = extent I R) (hm : z.mesh = stepSize I R)
    (ht : z.times = times I.vertices.length)
    (sz : Param.Size z.tasks z.times (c.tableOrder I.vertices.length))
    (num : z.queries.length ≤ c.localCount I.vertices.length) :
    let t := fieldOutput I a b R z.ports
    t.out = emitted z ∧ Fits t (fieldBudget c I.vertices.length) := by
  intro t
  let p := plainItems I a b R (extent I R) z.ports
  have h := items_le I a b R (extent I R) (Nat.add_le_add_right hp 2)
  have eq : p.out.map (Plain.query z.mesh (rounds I.vertices.length)) = z.queries := by
    rw [hm,hq]; exact items_eq ..
  have use := use_plain_spec eq sz num ht (fun _ => items_order I a b R (extent I R) z.ports)
  dsimp only at use
  rw [hl,hm,ht] at use
  exact ⟨use.1,charge_le (Nat.add_le_add_right h.work (256*(I.vertices.length+1))) use.2⟩

theorem field_output_spec (c : Series.Landmarks.Config) (I : Instance V) (a b : V) (R : Rat) :
    let z := c.wholeBook I a b R
    let t := fieldOutput I a b R z.ports
    t.out = emitted z ∧ Fits t (fieldBudget c I.vertices.length) :=
  field_output c I a b R _ (c.port_count I a b R) rfl rfl rfl rfl
    (c.book_size I a b R) (c.query_count I a b R)

theorem field_budget_poly (c : Series.Landmarks.Config) : Poly (fieldBudget c) :=
  let a := items_poly (c.port_poly.plus (constant 2))
  let b := plain_work_poly c.local_poly c.table_poly
  ((a.plus ((constant 256).times Poly.succ)).plus b).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
