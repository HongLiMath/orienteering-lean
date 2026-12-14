import Orienteering.BinaryUseCopies

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {J : Tables (Node V l)} {d : Draft (Node V l)}
    {net₀ : Program.Network (Node V l)} {Z₀ : Net (Node V l)}
    {z₀ : Book (Node V l)} {rs : List (Row (Node V l))}

variable {t₁ : V} {lo hi : Strip.State V}

open Calibration
variable {σ : Calibration.Choice} {mode : Mode} {pos : 0 < R}

variable {P M U D G : Nat} {extra : List (Proposal (Node V l))}

open Growth.Completion.Restricted.Series
variable {cfg : Landmarks.Config}

open Program.Parallel (arc)
variable {other : Program.Network V} {Y : Net V} {t₀ : Nat}
    {D₁ D₂ : Eval (Net V)}

variable {S : Tables (Node V (stepsize σ))}

variable {J₀ : Tables (Node V (stepsize Calibration.choice))}
    {inputs : List Fraction} {prices : List Rat}
    {nets : List (Program.Network V)} {copies₀ : List (Net V)}

abbrev Refined (V : Type) := Tables (Node V (stepsize Calibration.choice))

def SubData (k : Nat) (J : Refined V) (I : Instance V) :=
  let l := stepsize Calibration.choice
  Data (subWidth l I.vertices.length k) J (subdivide I l) 0

variable {S₀ : Refined V}

def makeBoards (T : Tables V) (N k : Nat) (s t : V) (nets : List (Net V)) :=
  let w := registerWidth N k
  let hs := scales T k w s
  let p := visit (direct T k w (N+1) s t) hs.out
  let q := useCopies w (N+1) hs.out nets
  (⟨p.out++q.out,hs.work+p.work+q.work+4*(p.out.length+1)⟩ : Eval _)

theorem Data.make_boards (h : Data k T I B) (ne : a₀ ≠ b₁)
    (c : Paired (NetworkCopy (registerWidth I.vertices.length k)) copies₀ (networks I a₀ b₁)) :
    let N := I.vertices.length
    let z := makeBoards T N k a₀ b₁ copies₀
    Paired (Copy (registerWidth N k)) z.out (graphs I a₀ b₁) ∧ z.work ≤ makeCost N k := by
  let N := I.vertices.length
  let w := registerWidth N k
  let hs := Binary.scales T k w a₀
  let f := direct T k w (N+1) a₀ b₁
  let g := Grid.build I a₀ b₁
  have a := register_ready N k
  obtain ⟨u,v⟩ := h.scales a₀ a.distances
  have l := Grid.guess_count I a₀
  have sp : ∀ p t, Holds (radiusBits k) p t → Copy w (f p).out (g t) ∧
      (f p).work ≤ Binary.directCost k w (N+1) := fun _ _ b => h.direct_spec a₀ b₁ a b
  obtain ⟨d,e⟩ := visit_spec u sp l
  obtain ⟨p,q⟩ := use_copies c (fun z m => (networks_limits h.raw ne z m).2) (networks_size I a₀ b₁) u l a.scale
  have len : (visit f hs.out).out.length ≤ N*N := by
    rw [d.length,List.length_map]
    exact l
  constructor
  · rw [graphs_parts]
    exact d.append p
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add v e) q)
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ len))

def solveBatches (T : Tables V) (S : Refined V) (N k : Nat) (s t : V)
    (xs : List (Batch Calibration.choice V)) :=
  let z := visit (radiusNet Calibration.choice T S N k s t) xs
  let g := makeBoards T N k s t z.out
  let a := solveAll (registerWidth N k) s t g.out
  (⟨a.out,z.work+(g.work+a.work+6)+4⟩ : Eval _)

def solveBatchCost (N k : Nat) :=
  visitCost (N*N) (radiusNetCost Calibration.choice N k)+armWork N k+4

theorem Data.solve_batches (a : Data k T I B) (h : SubData k S₀ I) (ne : a₀ ≠ b₁) :
    let N := I.vertices.length
    let z := solveBatches T S₀ N k a₀ b₁ (batches Calibration.choice I a₀ b₁)
    z.out = (DP.Packed.prepared a₀ b₁ (graphs I a₀ b₁)).out ∧
    z.work ≤ solveBatchCost N k ∧ z.out.length ≤ armCount N := by
  obtain ⟨z,r⟩ := a.all_radii h ne
  obtain ⟨e,d⟩ := a.make_boards ne z
  obtain ⟨u,p,q⟩ := solveAll_spec e (graphs_limits a.raw ne) a₀ b₁
  have f := graph_count I ne
  have w := Nat.le_trans p (Nat.add_le_add_right (Nat.mul_le_mul_right _ f) 1)
  have t := Nat.add_le_add_right (Nat.add_le_add d w) 6
  exact ⟨u,Nat.add_le_add_right (Nat.add_le_add r t) 4,
    Nat.le_trans q (Nat.mul_le_mul_right _ f)⟩

end Orienteering.Binary
