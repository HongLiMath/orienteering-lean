import Orienteering.BandAxisManyGroups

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


def groupsRate (N n k p j J : Nat) :=
  moveGroupCost N n k p j+attachCost (motionCap N k J 0)+6

theorem move_groups_le (A : V → Bool) (x : V) (lo : 0 ≤ l) (hi : 0 ≤ r)
    (D : Rat) (size : I.vertices.length ≤ n) (p j : Nat)
    (len : (jobs.flatMap Group.qs).length ≤ k) (ct : jobs.length ≤ J) :
    (moveGroups I A x l r D n k p j jobs).work ≤
      1+jobs.length*groupsRate I.vertices.length n k p j J := by
  induction jobs with
  | nil => simp [moveGroups]
  | cons u us ih =>
    rw [List.flatMap_cons,List.length_append] at len
    rw [List.length_cons] at ct
    have tail : (us.flatMap Group.qs).length ≤ k := by omega
    obtain ⟨a,b⟩ := move_group_le A x lo hi D size (j₀ := u) (k := k) (by omega) p j
    have small := groups_size I A x l r D n p j tail (J := J) (by omega) 0
    have glue := attach_le (b.enlarge (K := motionCap I.vertices.length k J 0) (by unfold motionCap; omega))
      (es := []) (Nat.zero_le _) small
    specialize ih tail (by omega)
    rw [moveGroups,List.length_cons,Nat.succ_mul us.length]
    dsimp only at a glue ⊢
    unfold groupsRate at *
    omega

theorem pathCap_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly fun N => pathCap N (f N) (g N) :=
  ((a.times input).plus ((constant 2).times a)).plus b

theorem motion_poly {f g u : Nat → Nat} (a : Poly f) (b : Poly g) (c : Poly u) :
    Poly fun N => motionCap N (f N) (g N) (u N) :=
  (((constant 2).times (pathCap_poly a c)).plus b).plus (constant 1)

theorem groups_rate_poly {f g u v w : Nat → Nat} (a : Poly f) (b : Poly g)
    (c : Poly u) (d : Poly v) (e : Poly w) :
    Poly fun N => groupsRate N (f N) (g N) (u N) (v N) (w N) := by
  have x := zone_poly a b c d
  have y := pathCap_poly b (constant 0)
  have z := (group_rate_poly y).plus ((constant 8).times ((y.plus y).plus (constant 1)))
  have h := ((x.plus x).plus z).plus (constant 6)
  exact (h.plus (attach_poly (motion_poly b e (constant 0)))).plus (constant 6)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
