import Orienteering.BandAxisFromRadius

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


variable {src : Source V} {s : Calibration.Choice}


/-- One construction of the unrounded network per radius. Both
quadratic lists of guesses are shared within this endpoint pair. -/
def generate (I : Instance V) (src : Source V) (a b : V) :=
  let hs := Grid.guesses I a
  let left := Meter.walk (direct I a b) hs
  let right := collect (fun R => perRadius (src a b R) (Grid.size I) hs) (Grid.radii I)
  let N := I.vertices.length
  (⟨left.out++right.out,left.work+right.work+32*(N*N+N+1)⟩ : Result _)

def generated (src : Source V) : Program.Builder V :=
  fun a b R => (src a b R).out

theorem generate_eq (I : Instance V) (src : Source V) :
    (fun a b => (generate I src a b).out) = Program.family I (generated src) (Grid.size I) := by
  funext a b
  simp only [generate,walk_out,direct_eq,collect_out,radius_eq,Program.family,Grid.graphs,generated]

def generateCost (N k q : Nat) :=
  counted (N*N) (directCost N) + repeated (N*N) (radiusCost N k q) + 32*(N*N+N+1)

theorem generate_le (I : Instance V) (src : Source V) (a b : V)
    (tasks : ∀ R ∈ Grid.radii I, (src a b R).work ≤ q ∧ (src a b R).out.arcs.length ≤ k) :
    (generate I src a b).work ≤ generateCost I.vertices.length k q := by
  have left := mapped (Grid.guess_count I a) (fun h _ => direct_le I a b h)
  have right := fits_collect (Grid.radius_count I) (fun R m =>
    radius_le (src a b R) (tasks R m).1 (tasks R m).2 I a)
  exact Nat.add_le_add_right (Nat.add_le_add left.work right.work) _

theorem generate_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => generateCost N (f N) (g N) :=
  ((counted_poly Poly.square direct_poly).plus
    (repeated_poly Poly.square (radius_poly a b))).plus
      ((constant 32).times ((Poly.square.plus input).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
