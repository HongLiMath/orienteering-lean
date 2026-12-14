import Orienteering.BandAxisAllRequests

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
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

variable {ports : List (Port V)} {offers : List (Proposal V)} {ex : List (Proposal V)}
    {qs₀ : List (Query V)} {d₀ : Draft V} {p₀ : Port V}

open Carve.Band.Boundary
variable {pot : V → Rat} {flag : V → Bool} {P : V → Bool}
    {X Y : Type} {grid₀ : V → Result X}

variable {lo hi : Strip.State V} {R₀ : Rat}

open Carve.Band.Boundary.Whole.Sweep.Metered

variable {entries : List (Request V)} {req : Request V} {steps : List (Rat × Rat)}


def pricePairs (es : List (Request V)) (limit η : Rat) (m : Nat) :=
  let jobs := es.map (fun r => r.asQuery.task)
  let prices := Fields.table jobs limit η m
  (⟨neighbors prices.out,prices.work+16*(es.length+prices.out.length+1)⟩ : Result _)

theorem price_eq (eq : entries.map Request.asQuery = book.queries) :
    (pricePairs entries book.limit book.mesh book.times).out = neighbors book.grid := by
  simp only [pricePairs,Fields.table_eq,Book.grid,Book.tasks,← eq,List.map_map,Function.comp_def]

def pricesCost (k : Nat) := Fields.amount k+16*(k+gridCount k+1)

theorem price_le (eq : entries.map Request.asQuery = book.queries)
    (h : Param.Size book.tasks book.times k) :
    (pricePairs entries book.limit book.mesh book.times).work ≤ pricesCost k := by
  have jobs : entries.map (fun r => r.asQuery.task) = book.tasks := by
    rw [Book.tasks,← eq,List.map_map]; rfl
  have ct := h.jobs
  rw [← jobs,List.length_map] at ct
  simp only [pricePairs,jobs,Fields.table_eq]
  exact Nat.add_le_add (Fields.table_le h book.limit book.mesh)
    (Nat.mul_le_mul_left 16 (Nat.add_le_add_right
      (Nat.add_le_add ct (grid_count h book.limit book.mesh)) 1))

theorem prices_poly : Poly pricesCost :=
  Fields.amount_poly.plus ((constant 16).times ((input.plus grid_poly).plus (constant 1)))

def priceAt (c : Parameters) (I : Instance V) (a b : V) (g : Rat) (nn : 0 ≤ β)
    (ports : List (Port V)) :=
  let N := I.vertices.length
  let t := allRequests c I (Loops.labels I a b ports) (ports.length+2) a g nn
  let v := pricePairs t.out (ceiling c N g) (spacingAt c N g) (countAt c N)
  (⟨(t.out,v.out),t.work+v.work+1024*(N+ports.length+1)⟩ : Result _)

def setupPrices (c : Parameters) (N : Nat) :=
  requestCost c N (stateBound c N)+pricesCost (order c N)+1024*(N+stateBound c N+1)

theorem setup_poly (c : Parameters) : Poly (setupPrices c) :=
  ((requests_poly c (stateBound_poly c)).plus (composed prices_poly (order_poly c))).plus
    ((constant 1024).times ((input.plus (stateBound_poly c)).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
