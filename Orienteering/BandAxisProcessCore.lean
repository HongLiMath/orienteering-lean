import Orienteering.BandAxisPreprocess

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


/-- Build the actual local tables before calling the growth procedure.
The two past sets can be recomputed by scans of the input enumeration. -/
def processCore (c : Parameters) (I : Instance V) (a x y : V) (g ρ : Rat)
    (nn : 0 ≤ β) (lo hi : Strip.State V) (w : Guess V) :=
  let d := localInput c I a x y g nn w
  let N := I.vertices.length
  let t := copyData (interior d.out.base x y ρ (betweenStates I a lo hi)) 4 (64*(N+1))
  let js := [job I (fun _ => true), job t.out d.out.keep]
  let z := Fields.catalog t.out d.out.keep js (ceiling c N g) (spacingAt c N g) (countAt c N)
  (⟨z.out,d.work+t.work+z.work+128*(N+1)⟩ : Result _)

def processCost (c : Parameters) (N : Nat) :=
  localWork c N+copyWork N 4 (64*(N+1))+interiorWork c N+128*(N+1)+scanBound c N

theorem process_eq (c : Parameters) (I : Instance V) (a x y : V) (g ρ : Rat)
    (nn : 0 ≤ β) (lo hi : Strip.State V) (w : Guess V) :
    (processCore c I a x y g ρ nn lo hi w).out =
      scanInterior c I a x y g β ρ nn w (betweenStates I a lo hi) := by
  simp only [processCore,local_eq,copy_eq,Fields.catalog_eq]
  rfl

theorem process_le (I : Instance V) (a x y : V) (g ρ : Rat)
    (nn : 0 ≤ β) (lo hi : Strip.State V) (ok : Bounded c.M c.U w) :
    Fits (processCore c I a x y g ρ nn lo hi w) (processCost c I.vertices.length) := by
  let P := betweenStates I a lo hi
  let K := interior (Search.space c I a x y g β nn w) x y ρ P
  have h := copy_le K 4 (64*(I.vertices.length+1))
  have kk : K.vertices = I.vertices := space_size c I a x y g nn w
  rw [kk] at h
  constructor
  · simp only [processCore,local_eq,copy_eq]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (local_le I a x y g nn ok) h)
      (readInterior_cost c I a x y g ρ nn w P)) _) (Nat.le_add_right ..)
  rw [process_eq]
  exact Nat.le_trans (scan_count c I a x y g ρ nn w P) (Nat.le_add_left ..)

theorem process_poly (c : Parameters) : Poly (processCost c) :=
  ((((local_poly c).plus (copy_poly input (constant 4) ((constant 64).times Poly.succ))).plus
    (interiorWork_poly c)).plus ((constant 128).times Poly.succ)).plus (scanBound_poly c)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
