import Orienteering.BandAxisSystems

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
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}

open Carve.Band.Boundary.Generate
variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}


/-- Each block triggers two vertex scans and at most one traversal
of the current forest. The traversal is bounded by the vertex count
even for a block which never appears in a useful ring. -/
def firstSlice (I : Instance V) (f : Wood V) (g : Rat) (base : V → Bool)
    (j : Nat) (b : Discount.Block V) : Result (Option (Reserve.Slice V)) :=
  let scan := (I.vertices.length+1)*(2*j+32)
  match Reserve.startPoint I base b with
  | none => ⟨none,scan⟩
  | some x =>
    match Reserve.farPoint I b g x with
    | none => ⟨none,scan⟩
    | some y =>
      let h := Rounding.followTree I f x y I.vertices.length
      ⟨some ⟨b,Reserve.stopAt I x g h.out⟩,scan+h.work+12*(h.out.length+1)⟩

theorem slice_eq (I : Instance V) (A : V → Bool) (l g : Rat) (base : V → Bool)
    (j : Nat) (b : Discount.Block V) :
    (firstSlice I (completeTree I A l) g base j b).out = Reserve.own I A l g base b := by
  unfold firstSlice Reserve.own Reserve.segment
  cases t : Reserve.startPoint I base b with
  | none => rfl
  | some x =>
    cases h : Reserve.farPoint I b g x <;> simp [h,Rounding.follow_eq,joinPath]

def sliceCost (N j : Nat) := (N+1)*(2*j+32)+Rounding.bridgeCost (3*N)+12*(N+1)

theorem slice_le (I : Instance V) (ht : tree.links.length ≤ 3*I.vertices.length)
    (g : Rat) (base : V → Bool) (j : Nat) (b : Discount.Block V) :
    (firstSlice I tree g base j b).work ≤ sliceCost I.vertices.length j := by
  let N := I.vertices.length
  have a : I.vertices.length ≤ 3*I.vertices.length := by omega
  have low : (N+1)*(2*j+32) ≤ sliceCost N j :=
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  unfold firstSlice
  dsimp only
  split
  · exact low
  next x _ =>
    split
    · exact low
    next y _ =>
      obtain ⟨len,lim⟩ := Rounding.follow_le a ht x y I.vertices.length
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans lim
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _)) _)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right len 1))

theorem slice_poly {f : Nat → Nat} (u : Poly f) :
    Poly fun N => sliceCost N (f N) :=
  ((Poly.succ.times (((constant 2).times u).plus (constant 32))).plus
    (Rounding.bridge_poly ((constant 3).times input))).plus ((constant 12).times Poly.succ)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
