import Orienteering.BandAxisTransferMatrix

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


/-- All products needed later by a query are stored. They are the
modified metric, the projected coordinate, and the membership mask
used to restore a vertex. Each post costs a bounded number of table
accesses for the two tests defining the mask. -/
def commonTables (I : Instance V) (p : V → Rat) (x : V) (us : List V) (nn : 0 ≤ β) :=
  let bits := tabulate I false (fun v =>
    ⟨Carve.Band.Boundary.mask I p us β v,40*(us.length+1)⟩)
  let positions := tabulate I (0:Rat) (fun v => ⟨p (retract x bits.out v),8⟩)
  let matrix := copyData (focused I x bits.out) 12 8
  let last := redirectAll matrix.out positions.out nn us
  (⟨(last.out,positions.out,bits.out),
    bits.work+positions.work+matrix.work+last.work+12⟩ : Result _)

theorem common_eq (I : Instance V) (p : V → Rat) (x : V) (us : List V) (nn : 0 ≤ β) :
    (commonTables I p x us nn).out =
      (Carve.Band.Boundary.common I p x us β nn,
        Carve.Band.Boundary.project I p x us β,Carve.Band.Boundary.mask I p us β) := by
  simp only [commonTables,(redirect_spec ..).1,copy_eq,tabulated]
  rfl

def commonWork (N k : Nat) :=
  tabWork N (40*(k+1))+tabWork N 8+copyWork N 12 8+redirectWork N k+12

theorem common_le (I : Instance V) (p : V → Rat) (x : V) (nn : 0 ≤ β) {us : List V} (le : us.length ≤ k) :
    (commonTables I p x us nn).work ≤ commonWork I.vertices.length k := by
  let bits := tabulate I false (fun v =>
    ⟨Carve.Band.Boundary.mask I p us β v,40*(us.length+1)⟩)
  let pos := tabulate I (0:Rat) (fun v => ⟨p (retract x bits.out v),8⟩)
  let J := focused I x bits.out
  have last := (redirect_spec (copyData J 12 8).out pos.out nn us).2.2
  rw [copy_eq] at last
  have top : redirectWork I.vertices.length us.length ≤ redirectWork I.vertices.length k :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  dsimp only [commonTables]
  rw [copy_eq]
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add ?_ ?_) (copy_le J 12 8)) (Nat.le_trans last top)) _
  · apply tab_le
    exact fun _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right le 1)
  apply tab_le
  exact fun _ => Nat.le_refl _

theorem common_poly (k : Nat) : Poly fun N => commonWork N k :=
  ((((tab_poly input (constant _)).plus (tab_poly input (constant 8))).plus
    (copy_poly input (constant 12) (constant 8))).plus (redirect_poly k)).plus (constant 12)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
