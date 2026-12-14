import Orienteering.BandAxisGroupMotion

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


def moveGroups (I : Instance V) (A : V → Bool) (x : V) (l r D : Rat) (n k p j : Nat) :
    List (Group V) → Result (Motion V)
  | [] => ⟨⟨[],[],[]⟩,1⟩
  | u::us =>
    let a := moveGroup I A x l r D n k p j u
    let b := moveGroups I A x l r D n k p j us
    let c := attach a.out [] b.out
    ⟨c.out,a.work+b.work+c.work+6⟩

theorem groups_out (I : Instance V) (A : V → Bool) (x : V) (l r D : Rat) (n k p j : Nat)
    (jobs : List (Group V)) :
    (moveGroups I A x l r D n k p j jobs).out =
      ⟨flowEdges I A l D n p jobs,flowEdges I A r D n p jobs,flowMoves I A x l r D n p jobs⟩ := by
  induction jobs with
  | nil => rfl
  | cons u us ih =>
    simp only [moveGroups,attach_eq,ih,moveGroup,priceGroup_eq,oneMotion,change_eq,
      flowEdges,flowMoves,all_cons,List.append_nil,shift]

def motionCap (N k J T : Nat) := 2*pathCap N k T+J+1

theorem groups_size (I : Instance V) (A : V → Bool) (x : V) (l r D : Rat) (n p j : Nat)
    (len : (jobs.flatMap Group.qs).length ≤ k) (ct : jobs.length ≤ J) (T : Nat) :
    SmallMotion (moveGroups I A x l r D n k p j jobs).out (motionCap I.vertices.length k J T) := by
  obtain ⟨a,b⟩ := batch_size I A l D n p jobs
  obtain ⟨e,f⟩ := batch_size I A r D n p jobs
  have t := Nat.mul_le_mul_right I.vertices.length len
  rw [groups_out]
  simp only [motionCap,pathCap,flowEdges,flowMoves]
  refine ⟨by dsimp only; omega,by dsimp only; omega,?_,?_⟩
  · simp only [shift_size]; omega
  apply Payload.mono (shift_bound (hubAt x) (Batch.solveGroup I A l D n p)
    (Batch.solveGroup I A r D n p) jobs)
  unfold weight
  unfold Batch.allArcs at b f
  omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
