import Orienteering.BandAxisCostedPairs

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


def frameRoom (N : Nat) := 3*N*N

theorem frame_room (I : Instance V) (A : V → Bool) (pos : 0 ≤ l) :
    (increments (Growth.run I A l).periods).length ≤ frameRoom I.vertices.length :=
  Nat.le_trans (increments_bound (Growth.record I A pos).1).1
    (Nat.mul_le_mul_right _ (Growth.length_bound I A pos))

def blockVisit (N j : Nat) := 16*(N+1)+2*j+64
def filterWork (N k j : Nat) := (k+(N+1)*(N+1)+1)*(4*blockVisit N j+16)

/-- For each frame and root, test all demands for freeness and
test admissibility on at most one square table of vertex pairs.
A block mask may require looking up both component representatives. -/
def readBlocks (I : Instance V) (Z : Zone V) (qs : Pairs V) (fs : List (Frame V)) (j : Nat) :=
  let N := I.vertices.length
  let bs := increments fs
  let ts := collect (fun b =>
    let ok := Discount.free qs b && Zone.acceptsBlock I Z b
    ⟨if ok then [b] else [],filterWork N qs.length j⟩) bs
  (⟨ts.out,ts.work+32*(fs.length+bs.length+1)*(N+1)⟩ : Result _)

theorem readBlocks_eq (I : Instance V) (Z : Zone V) (qs : Pairs V) (fs : List (Frame V))
    (j : Nat) : (readBlocks I Z qs fs j).out = Zone.pool I Z fs qs := by
  simp only [readBlocks,collect_out,Zone.pool,Discount.eligible]
  generalize increments fs = bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons,ih,List.filter_cons]
    cases h : Discount.free qs b <;> cases q : Zone.acceptsBlock I Z b <;>
      simp [q]

def blocksCost (N k j : Nat) :=
  repeated (frameRoom N) (filterWork N k j)+32*(3*N+frameRoom N+1)*(N+1)

theorem readBlocks_le (I : Instance V) (A : V → Bool) (pos : 0 ≤ l)
    (Z : Zone V) (len : qs.length ≤ k) (j : Nat) :
    let z := readBlocks I Z qs (Growth.run I A l).periods j
    z.work ≤ blocksCost I.vertices.length k j ∧ z.out.length ≤ frameRoom I.vertices.length := by
  have cap := frame_room I A pos
  have steps := Growth.length_bound I A pos
  constructor
  · dsimp only [readBlocks]
    refine Nat.add_le_add (fits_collect cap ?_).work (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 32 (Nat.add_le_add_right (Nat.add_le_add steps cap) 1)))
    intro b _
    refine ⟨Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right len _) 1),?_⟩
    dsimp only
    split
    · simp only [List.length_cons,List.length_nil,filterWork]
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    exact Nat.zero_le _
  rw [readBlocks_eq]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_filter_le ..) cap)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
