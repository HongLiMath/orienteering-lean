import Orienteering.BandAxisFromPair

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


def play (I : Instance V) (src : Source V) (a b : V) : List V → Result (List (List V))
  | [] => ⟨[],1⟩
  | u::us =>
    let gl := generate I src a u
    let gr := generate I src u b
    let left := DP.Packed.prepared a u gl.out
    let right := DP.Packed.prepared u b gr.out
    let tail := play I src a b us
    let out := (left.out.map (fun p => p++[u]) ++ right.out.map (fun p => u::p)) ++ tail.out
    ⟨out,gl.work+gr.work+left.work+right.work+tail.work+
        (left.out.length+right.out.length)*(I.vertices.length+8)+10⟩

def pay (I : Instance V) (src : Source V) (a b : V) (B : Rat) :=
  let ps := play I src a b (pivots I a b)
  let z := DP.Packed.winner I a b B ps.out
  (⟨z.out,ps.work+z.work+5*I.vertices.length+4⟩ : Result (List V))

def creation (I : Instance V) (src : Source V) (a b : V) (us : List V) :=
  Param.visits (fun z : V × V => (generate I src z.1 z.2).work)
    (us.flatMap fun u => [(a,u),(u,b)])

theorem play_eq (I : Instance V) (src : Source V) (a b : V) (us : List V) :
    let z := DP.Packed.runPivots (fun i j => (generate I src i j).out) a b I.vertices.length us
    (play I src a b us).out = z.out ∧
    (play I src a b us).work = z.work + creation I src a b us := by
  induction us with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    unfold creation at ih ⊢
    simp only [play,DP.Packed.runPivots,ih.1,ih.2,List.flatMap_cons,List.cons_append,
      List.nil_append,Param.visits]
    exact ⟨trivial,by omega⟩

theorem pay_eq (I : Instance V) (src : Source V) (a b : V) (B : Rat)
    (same : generated src = Calibration.builder s I) :
    (pay I src a b B).out = (terminal s I a b B).out ∧
    (pay I src a b B).work =
      (terminal s I a b B).work + creation I src a b (pivots I a b) := by
  have h := play_eq I src a b (pivots I a b)
  rw [generate_eq,same] at h
  simp only [pay,terminal,DP.Packed.runFamily,h.1,h.2]
  exact ⟨trivial,by omega⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
