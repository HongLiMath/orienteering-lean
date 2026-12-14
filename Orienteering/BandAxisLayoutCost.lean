import Orienteering.BandAxisMoveLayout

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


def passage (N n k p j J T : Nat) :=
  (1+J*groupsRate N n k p j J)+attachCost (motionCap N k J T)+6

def motionWork (N n k p j J T m : Nat) := 1+m*passage N n k p j J T

theorem layout_cost (A : V → Bool) (x : V) (lo : 0 ≤ l) (hi : 0 ≤ r) (D : Rat)
    (size : I.vertices.length ≤ n) (p j : Nat) (len : d.units ≤ k)
    (num : d.groups.length ≤ J) (links : d.transitions.length ≤ T) :
    (changeLayout I A x l r D n k p j d).work ≤
      motionWork I.vertices.length n k p j J T (depthOf d) := by
  induction d with
  | stop => simp [changeLayout,depthOf,motionWork]
  | gap _ d ih =>
    specialize ih len num links
    rw [depthOf,motionWork,Nat.succ_mul]
    simp only [changeLayout]
    unfold motionWork at ih
    unfold passage at ih ⊢
    omega
  | win _ jobs es _ _ d ih =>
    simp only [Layout.units,Layout.groups,Layout.transitions,List.length_append,
      List.flatMap_append] at len num links
    have ct : jobs.length ≤ J := by omega
    have bound : (jobs.flatMap Group.qs).length ≤ k := by omega
    have small : d.units ≤ k := by unfold Layout.units; omega
    have tail : d.groups.length ≤ J := by omega
    have tr : d.transitions.length ≤ T := by omega
    have paid := Nat.le_trans (move_groups_le A x lo hi D size p j bound ct)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ct) _)
    have glue := attach_le (groups_size I A x l r D n p j bound ct T)
      (es := es) (by unfold motionCap pathCap; omega)
      (motion_size I A x l r D n p j small tail tr)
    specialize ih small tail tr
    rw [depthOf,motionWork,Nat.succ_mul]
    simp only [changeLayout]
    unfold motionWork at ih
    unfold passage at ih ⊢
    omega

theorem motion_work_poly {f g u v w t m : Nat → Nat} (a : Poly f) (b : Poly g)
    (c : Poly u) (d : Poly v) (e : Poly w) (h : Poly t) (r : Poly m) :
    Poly fun N => motionWork N (f N) (g N) (u N) (v N) (w N) (t N) (m N) := by
  have q := (constant 1).plus (e.times (groups_rate_poly a b c d e))
  have l := (q.plus (attach_poly (motion_poly b e h))).plus (constant 6)
  exact (constant 1).plus (r.times l)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
