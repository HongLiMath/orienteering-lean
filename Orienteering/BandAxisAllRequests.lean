import Orienteering.BandAxisIssueJob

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

variable {plan₀ : Carve.Plan V} {s₀ : Settings V}


def allRequests (c : Parameters) (I : Instance V) (L : DP.Labels V) (k : Nat)
    (a : V) (g : Rat) (nn : 0 ≤ β) :=
  let gs := Search.generate I c.M c.U
  let ids := List.range k
  let t := collect (fun i =>
    collect (fun j =>
      collect (fun y => Meter.walk (prepareItem c I L i j a y g nn k) gs.out)
        I.vertices) ids) ids
  (⟨t.out,gs.work+t.work+8*(k+1)⟩ : Result _)

theorem requests_eq (c : Parameters) (I : Instance V) (L : DP.Labels V) (k : Nat)
    (a : V) (g : Rat) (nn : 0 ≤ β) :
    (allRequests c I L k a g nn).out.map Request.asQuery = allQueries c I L k a g β nn := by
  simp only [allRequests,(Search.generate_eq ..).1,collect_out,walk_out,List.map_flatMap,
    List.map_map,Function.comp_def,issue_eq,allQueries,Search.batch]

theorem issue_mono (c : Parameters) (N : Nat) (h : k ≤ K) :
    issueCost c N k ≤ issueCost c N K := by
  have v := Nat.mul_le_mul_left 32 (Nat.add_le_add_right (Nat.add_le_add_right h N) 1)
  have t := Nat.mul_le_mul_left N (Nat.add_le_add_right (Nat.add_le_add_right v 1) 2)
  unfold issueCost copyWork tabWork counted
  omega

def requestCost (c : Parameters) (N k : Nat) :=
  Search.cost c.M c.U N + repeated k (repeated k (repeated N
    (counted (guessesBound c.M c.U N) (issueCost c N k)))) + 8*(k+1)

theorem requests_le (c : Parameters) (I : Instance V) (L : DP.Labels V)
    (a : V) (g : Rat) (nn : 0 ≤ β) (h : k ≤ K) :
    (allRequests c I L k a g nn).work ≤ requestCost c I.vertices.length K := by
  have num : (List.range k).length ≤ K := by rw [List.length_range]; exact h
  have rows := fits_collect num (fun i _ =>
    fits_collect num (fun j _ =>
      fits_collect (Nat.le_refl I.vertices.length) (fun y _ =>
        mapped (guesses_count I c.M c.U) (fun w m => Nat.le_trans
          (issue_le I L i j a y g nn k ((guess_mem I).mp m)) (issue_mono c _ h)))))
  obtain ⟨eq,le⟩ := Search.generate_eq I c.M c.U
  simp only [allRequests,eq]
  exact Nat.add_le_add (Nat.add_le_add le rows.work)
    (Nat.mul_le_mul_left 8 (Nat.add_le_add_right h 1))

theorem requests_poly (c : Parameters) {f : Nat → Nat} (h : Poly f) :
    Poly fun N => requestCost c N (f N) :=
  ((Search.cost_poly c.M c.U).plus (repeated_poly h (repeated_poly h (repeated_poly input
    (counted_poly (guesses_poly c.M c.U) (issue_poly c h)))))).plus
      ((constant 8).times (h.plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
