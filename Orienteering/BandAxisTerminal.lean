import Orienteering.BandAxisNetworkCap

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

variable {draft : Draft (Node V m)} {lo hi : Strip.State V} {s : Calibration.Choice}

open Calibration Series.Landmarks
variable {pos : 0 < R} {j₀ : Mode} {other : Program.Network V}


/-- This phase starts with the family of rounded graphs. The code
reads the paths, runs all pivot tables and selects the final route. -/
def terminal (s : Calibration.Choice) (I : Instance V) (a b : V) (B : Rat) :=
  DP.Packed.runFamily I (Program.family I (Calibration.builder s I) (Grid.size I)) a b B

def terminalCost (s : Calibration.Choice) (N : Nat) :=
  DP.Packed.total N (networkCap s N) + DP.Packed.opening N (networkCap s N)

theorem terminal_poly (s : Calibration.Choice) : Poly (terminalCost s) :=
  (DP.Packed.total_poly (network_poly s)).plus (DP.Packed.opening_poly (network_poly s))

theorem terminal_bound (s : Calibration.Choice) (I : Instance V) (a b : V) (B : Rat) :
    (terminal s I a b B).work ≤ terminalCost s I.vertices.length := by
  have size := builder_size s I
  have nums : Program.Counts I (Calibration.builder s I) (networkCap s I.vertices.length) :=
    fun x y ne R m => ⟨(size x y ne R m).1,(size x y ne R m).2.1⟩
  rw [terminal,(DP.Packed.runFamily_eq ..).2]
  exact Nat.add_le_add (DP.Packed.total_le I _ a b B nums) (DP.Packed.readWork_le I _ a b size)

theorem terminal_output (I : Instance V) (a b : V) (B : Rat) :
    (terminal Calibration.choice I a b B).out = Calibration.algorithm I a b B :=
  (DP.Packed.runFamily_eq ..).1

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
