import Orienteering.BandAxisScanCollection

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


def frontCost (N k : Nat) := 64*(N+1)*(N+k+1)

def computePorts (c : Parameters) (I : Instance V) (a : V) (g ρ : Rat) (nn : 0 ≤ β) :=
  let tab := computeScans c I a g ρ nn
  let ws := Generate.enumerate I.vertices (2*c.M)
  let N := I.vertices.length
  let result := collect (fun xy : V × V =>
    collect (fun D : List V =>
      Meter.walk (fun φ =>
        ⟨Port.mk xy.2 (adjustedFront I a xy.1 xy.2 β ρ D φ),frontCost N D.length⟩)
        tab.out) ws.out) (Strip.orderedPairs I)
  (⟨result.out,tab.work+ws.work+result.work+24*(N*N+N+1)⟩ : Result _)

theorem ports_eq (c : Parameters) (I : Instance V) (a : V) (g ρ : Rat) (nn : 0 ≤ β) :
    (computePorts c I a g ρ nn).out = extraPorts c I a g β ρ nn := by
  simp only [computePorts,collect_out,walk_out,scans_eq,(Generate.enumerate_eq ..).1,extraPorts]

def portCost (c : Parameters) (N : Nat) :=
  allScanCost c N+Generate.wordCost N (2*c.M)+
    repeated (N*N) (repeated (listBound N (2*c.M))
      (counted (scansBound c N) (frontCost N (2*c.M))))+24*(N*N+N+1)

theorem ports_le (c : Parameters) (I : Instance V) (a : V) (g ρ : Rat) (nn : 0 ≤ β) :
    (computePorts c I a g ρ nn).work ≤ portCost c I.vertices.length := by
  obtain ⟨ws,le⟩ := Generate.enumerate_eq I.vertices (2*c.M)
  simp only [computePorts,ws,scans_eq]
  refine Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (scans_le c I a g ρ nn) le) (fits_collect (Strip.pair_size I) ?_).work) _
  intro xy _
  apply fits_collect (words_size ..)
  intro D mem
  apply mapped (scans_count ..)
  exact fun _ _ => Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add_left (Landmark.word_length mem) _) 1)

theorem port_cost_poly (c : Parameters) : Poly (portCost c) := by
  have front : Poly fun N => frontCost N (2*c.M) := ((constant 64).times Poly.succ).times
    ((input.plus (constant _)).plus (constant 1))
  have rows := repeated_poly Poly.square (repeated_poly (list_poly input (2*c.M))
    (counted_poly (scans_poly c) front))
  exact (((all_scan_poly c).plus (Generate.word_poly input _)).plus rows).plus
    ((constant 24).times ((Poly.square.plus input).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
