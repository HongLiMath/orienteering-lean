import Orienteering.BandAxisProcessCore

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


def computeScans (c : Parameters) (I : Instance V) (a : V) (g ρ : Rat) (nn : 0 ≤ β) :=
  let gs := Search.generate I c.M c.U
  let states := Strip.states I
  let ts := collect (fun xy =>
    collect (fun lo =>
      collect (fun hi =>
        collect (processCore c I a xy.1 xy.2 g ρ nn lo hi) gs.out) states) states)
    (Strip.orderedPairs I)
  (⟨ts.out,gs.work+ts.work+48*(Strip.space I.vertices.length+1)⟩ : Result _)

theorem scans_eq (c : Parameters) (I : Instance V) (a : V) (g ρ : Rat) (nn : 0 ≤ β) :
    (computeScans c I a g ρ nn).out = allScans c I a g β ρ nn := by
  simp only [computeScans,(Search.generate_eq ..).1,collect_out,process_eq,allScans]

def allScanCost (c : Parameters) (N : Nat) :=
  Search.cost c.M c.U N +
    repeated (N*N) (repeated (Strip.space N) (repeated (Strip.space N)
      (repeated (guessesBound c.M c.U N) (processCost c N)))) + 48*(Strip.space N+1)

theorem scans_le (c : Parameters) (I : Instance V) (a : V) (g ρ : Rat) (nn : 0 ≤ β) :
    (computeScans c I a g ρ nn).work ≤ allScanCost c I.vertices.length := by
  obtain ⟨out,le⟩ := Search.generate_eq I c.M c.U
  have rows := fits_collect (Strip.pair_size I) (fun xy _ =>
    fits_collect (Strip.states_le I) (fun lo _ =>
      fits_collect (Strip.states_le I) (fun hi _ =>
        fits_collect (guesses_count I c.M c.U) (fun w m =>
          process_le I a xy.1 xy.2 g ρ nn lo hi ((guess_mem I).mp m)))))
  simp only [computeScans,out]
  exact Nat.add_le_add_right (Nat.add_le_add le rows.work) _

theorem all_scan_poly (c : Parameters) : Poly (allScanCost c) :=
  ((Search.cost_poly c.M c.U).plus (repeated_poly Poly.square (repeated_poly Poly.space
    (repeated_poly Poly.space (repeated_poly (guesses_poly c.M c.U) (process_poly c)))))).plus
    ((constant 48).times (Poly.space.plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
