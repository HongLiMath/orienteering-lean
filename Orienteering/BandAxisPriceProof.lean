import Orienteering.BandAxisPriceJobs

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


set_option maxHeartbeats 380000 in
theorem priceAt_spec (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β) :
    let N := I.vertices.length
    let z := build c I a b g β ρ nn
    let table := priceAt c I a b g nn z.ports
    table.out.1.map Request.asQuery = z.queries ∧
    table.out.2 = neighbors z.grid ∧ table.out.2.length ≤ gridCount (order c N) ∧
    table.work ≤ setupPrices c N := by
  intro N z table
  have cap : z.ports.length+2 ≤ stateBound c N := (book_size c I a b g ρ nn).1
  have ord : Param.Size z.tasks z.times (order c N) := batch_order c I a b g ρ nn
  have first : table.out.1.map Request.asQuery = z.queries :=
    requests_eq c I (z.states I a b) (z.ports.length+2) a g nn
  have second : table.out.2 = neighbors z.grid := price_eq (book := z) first
  refine ⟨first,second,?_,?_⟩
  · rw [second]
    exact Nat.le_trans (neighbor_length _) (grid_count ord z.limit z.mesh)
  exact Nat.add_le_add (Nat.add_le_add (requests_le c I (z.states I a b) a g nn cap)
    (price_le (book := z) first ord)) (Nat.mul_le_mul_left 1024 (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right z.ports.length 2) cap) N) 1))

omit [DecidableEq V] in
theorem emit_bound (h : Shape c N u) (js : List Job) (limit η : Rat)
    (e : DP.Arc u.task.U)
    (m : e ∈ @whole u.task.U u.task.eq u.task.data u.task.keep u.plan u.scheme
      η limit (countAt c N) u.n u.precision js u.layout) :
    e.emit.length ≤ traceCap c N := by
  letI := u.task.eq
  have t := whole_walk m
  rw [h.size,h.small,h.large,h.cuts] at t
  exact Nat.le_trans t (walk_mono h.units h.links h.gaps _ _ _ _)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
