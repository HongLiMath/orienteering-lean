import Orienteering.BandAxisGroupBudget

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


def depthOf : Layout V → Nat
  | .stop _ _ => 0
  | .gap _ d | .win _ _ _ _ _ d => depthOf d + 1

theorem depth_layout (I : Instance V) (g : Rat) (D H : Nat) (Z : List V)
    (gap : V × V → Gap.Slot V) (y : V) (p : V → Rat) (f : Rat) (ps : List (Part V)) :
    depthOf (layout I g D H Z gap y p f ps) = ps.length := by
  induction ps with
  | nil => rfl
  | cons t ps ih => cases t <;> simp only [layout,depthOf,List.length_cons,ih]

theorem query_depth (c : Parameters) (I : Instance V) (a b : V) (g ρ : Rat) (nn : 0 ≤ β)
    (mem : u ∈ (build c I a b g β ρ nn).queries) : depthOf u.layout ≤ c.M := by
  change u ∈ allQueries c I _ _ a g β nn at mem
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
  simp only [item,request,queryOf,board,depth_layout]
  exact ((guess_mem I).mp m).2.2.1

def changeLayout (I : Instance V) (A : V → Bool) (x : V) (l r D : Rat) (n k p j : Nat) :
    Layout V → Result (Motion V)
  | .stop _ _ => ⟨⟨[],[],[]⟩,1⟩
  | .gap _ d =>
    let t := changeLayout I A x l r D n k p j d
    ⟨t.out,t.work+4⟩
  | .win _ jobs es _ _ d =>
    let t := moveGroups I A x l r D n k p j jobs
    let v := changeLayout I A x l r D n k p j d
    let z := attach t.out es v.out
    ⟨z.out,t.work+v.work+z.work+6⟩

theorem change_layout_eq (I : Instance V) (A : V → Bool) (x : V) (l r D : Rat) (n k p j : Nat)
    (d : Layout V) :
    (changeLayout I A x l r D n k p j d).out =
      ⟨runPaths I A l D n p d,runPaths I A r D n p d,runChanges I A x l r D n p d⟩ := by
  induction d with
  | stop => rfl
  | gap _ _ ih => exact ih
  | win _ _ _ _ _ _ ih =>
    simp only [changeLayout,attach_eq,groups_out,ih]; rfl

theorem motion_size (I : Instance V) (A : V → Bool) (x : V) (l r D : Rat) (n p j : Nat)
    (len : d.units ≤ k) (ct : d.groups.length ≤ J) (tr : d.transitions.length ≤ T) :
    SmallMotion (changeLayout I A x l r D n k p j d).out (motionCap I.vertices.length k J T) := by
  have a := all_sizes I A x l r D n p d
  have b := (all_sizes I A x r l D n p d).1
  have count := Nat.mul_le_mul_right I.vertices.length len
  rw [change_layout_eq,motionCap,pathCap]
  refine ⟨by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,?_⟩
  apply Payload.mono (changing I A x l r D n p d)
  unfold pathCap
  omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
