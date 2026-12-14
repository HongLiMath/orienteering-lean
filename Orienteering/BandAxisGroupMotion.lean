import Orienteering.BandAxisMotion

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


def oneMotion (hub : V) (l r : List (Trip V)) :=
  let t := changeGroup hub l r
  (⟨Motion.mk (arcs l) (arcs r) t.out,t.work+8*(weight l+weight r+1)⟩ : Result _)

def oneCost (k : Nat) := groupRate k+8*(k+k+1)

omit [DecidableEq V] in
theorem one_le (hub : V) (l : weight ts ≤ k) (r : weight us ≤ k) :
    (oneMotion hub ts us).work ≤ oneCost k ∧
      SmallMotion (oneMotion hub ts us).out (2*k+1) := by
  refine ⟨Nat.add_le_add (change_le hub l r) (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add l r) 1)),?_⟩
  simp only [oneMotion,change_eq]
  have h : weight ts+weight us ≤ 2*k+1 := by omega
  refine ⟨?_,?_,?_,Payload.mono (connect_le hub ts us) h⟩
  · unfold weight at l; dsimp only; omega
  · unfold weight at r; dsimp only; omega
  simp only [connect_size]
  unfold weight at l r; omega

theorem solved_weight (I : Instance V) (A : V → Bool) (l D : Rat) (n p : Nat)
    (h : j₀.qs.length ≤ k) :
    weight (Batch.solveGroup I A l D n p j₀) ≤ pathCap I.vertices.length k 0 := by
  obtain ⟨size,lim⟩ := group_size I A l D n p j₀
  have le := Nat.le_trans (Nat.le_of_eq size) h
  rw [weight,pathCap,Nat.add_zero]
  exact Nat.add_le_add (Nat.le_trans (flat_bound lim) (Nat.mul_le_mul_right _ le))
    (Nat.mul_le_mul_left _ le)

def moveGroup (I : Instance V) (A : V → Bool) (x : V) (l r D : Rat) (n k p j : Nat)
    (u : Group V) :=
  let left := priceGroup I A l D n k p j u
  let right := priceGroup I A r D n k p j u
  let t := oneMotion (hubAt x u) left.out right.out
  (⟨t.out,left.work+right.work+t.work+6⟩ : Result _)

def moveGroupCost (N n k p j : Nat) :=
  let f := zoneWork N n k p j
  f+f+oneCost (pathCap N k 0)+6

theorem move_group_le (A : V → Bool) (x : V) (lo : 0 ≤ l) (hi : 0 ≤ r)
    (D : Rat) (size : I.vertices.length ≤ n) (len : j₀.qs.length ≤ k) (p j : Nat) :
    let t := moveGroup I A x l r D n k p j j₀
    t.work ≤ moveGroupCost I.vertices.length n k p j ∧
    SmallMotion t.out (2*pathCap I.vertices.length k 0+1) := by
  have z := one_le (hubAt x j₀) (solved_weight I A l D n p len) (solved_weight I A r D n p len)
  simp only [moveGroup,priceGroup_eq]
  exact ⟨Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (priceGroup_le A lo D size len p j)
      (priceGroup_le A hi D size len p j)) z.1) _,z.2⟩

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
