import Orienteering.BandAxisMatrix
import Orienteering.BandAxisGateway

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


def redirect (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ β) : Result (Instance V) :=
  let d := matrix I (via I p z β)
  let K := metricAt I p z β nn
  have hd : d.out = K.d := by
    funext u v
    rw [show d = matrix I (via I p z β) from rfl,matrix_eq]
    exact (via_spec ..).1
  ⟨replaceData K d.out I.w hd rfl,d.work+3⟩

def redirectCost (N : Nat) := matrixWork N (24*N+27)+3

theorem redirect_eq (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ β) :
    (redirect I p z nn).out = metricAt I p z β nn := by
  unfold redirect; dsimp only; apply replaceData_eq

theorem redirect_cell_le (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ β) :
    (redirect I p z nn).work ≤ redirectCost I.vertices.length :=
  Nat.add_le_add_right (matrix_le I (via I p z β) (fun x y => (via_spec I p z β x y).2)) 3

/-- Complete one matrix before the next post is processed. -/
def redirectAll (I : Instance V) (p : V → Rat) (nn : 0 ≤ β) :
    List V → Result (Instance V)
  | [] => ⟨I,1⟩
  | z::zs =>
    let t := redirectAll I p nn zs
    let u := redirect t.out p z nn
    ⟨u.out,t.work+u.work+4⟩

def redirectWork (N k : Nat) := 1+k*(redirectCost N+4)

theorem redirect_spec (I : Instance V) (p : V → Rat) (nn : 0 ≤ β) (vs : List V) :
    (redirectAll I p nn vs).out = impose I p β nn vs ∧
    (redirectAll I p nn vs).out.vertices = I.vertices ∧
    (redirectAll I p nn vs).work ≤ redirectWork I.vertices.length vs.length := by
  induction vs with
  | nil => simp [redirectAll,impose,redirectWork]
  | cons v vs ih =>
    have h := redirect_cell_le (redirectAll I p nn vs).out p v nn
    rw [ih.2.1] at h
    rw [redirectAll,impose]
    dsimp only
    refine ⟨by rw [redirect_eq,ih.1],?_,?_⟩
    · rw [redirect_eq]; exact ih.2.1
    have w := ih.2.2
    rw [redirectWork,List.length_cons,Nat.succ_mul vs.length]
    unfold redirectWork at w
    omega

theorem redirect_poly (k : Nat) : Poly fun N => redirectWork N k :=
  let p := (matrix_poly input (((constant 24).times input).plus (constant 27))).plus (constant 3)
  (constant 1).plus ((constant k).times (p.plus (constant 4)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
