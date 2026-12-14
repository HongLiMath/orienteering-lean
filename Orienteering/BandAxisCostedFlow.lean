import Orienteering.BandAxisCountOpened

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

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}


/-- Use the number of possible fractional edges to size the work
arrays of the rounding algorithm. In particular, do not assume an
integral feasible flow for a trial that may have been guessed badly. -/
def roundingRoom (n k p m : Nat) := 3*n+2*(m+responseSize n k p)+1

def residualWork (j m : Nat) := j+8+m*(2*j+16)

def integerArcs (I : Instance V) (tree : Wood V) (d : V × V → Rat)
    (bs : List (Discount.Block V)) (qs : Pairs V) (n k p j m : Nat) :=
  let f := fractionalRun I d j m bs qs n p
  let z := Rounding.roundFlow (roundingRoom n k p m) (residualWork j m) I tree
    (residual d bs) Prod.fst f.out.zipIdx bs (Discount.amount (iterations qs n p))
  (⟨z.out,f.work+4*f.out.length+z.work+24⟩ : Result _)

theorem integer_eq (I : Instance V) (tree : Wood V) (d : V × V → Rat)
    (bs : List (Discount.Block V)) (qs : Pairs V) (n k p j m : Nat) :
    (integerArcs I tree d bs qs n k p j m).out = Discount.flow I tree d bs qs n p := by
  simp only [integerArcs,Rounding.round_eq,fractional_eq,Discount.flow]

def roundedWork (n k p j m : Nat) :=
  Fraction.budget n j m k p+4*responseSize n k p+
    Rounding.cost (roundingRoom n k p m) (residualWork j m)+24

theorem integer_spec (hi : I.vertices.length ≤ n) (ht : tree.links.length ≤ 3*n)
    (len : qs.length ≤ k) (sz : blocks.length ≤ m) (d : V × V → Rat) (j p : Nat) :
    let K := roundingRoom n k p m
    let z := integerArcs I tree d blocks qs n k p j m
    z.work ≤ roundedWork n k p j m ∧ z.out.length ≤ K+K*K := by
  intro K z
  let t := fractionalRun I d j m blocks qs n p
  obtain ⟨work,size⟩ := fraction_spec I d j p hi len sz
  have fuel : 2*(blocks.length+t.out.zipIdx.length)+1 ≤ K := by
    rw [List.length_zipIdx]
    exact Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add sz size))
      (Nat.le_add_left ..)) _
  have bb : I.vertices.length ≤ K := by unfold K roundingRoom; omega
  have hh : tree.links.length ≤ K := by unfold K roundingRoom; omega
  let r := residualWork j m
  let v := Discount.amount (iterations qs n p)
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add work
      (Nat.mul_le_mul_left 4 size))
      (Rounding.round_le bb hh fuel r (residual d blocks) Prod.fst v)) _,
    rounded_size bb hh fuel r (residual d blocks) Prod.fst v⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
