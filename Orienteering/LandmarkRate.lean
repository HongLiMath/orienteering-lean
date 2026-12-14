import Orienteering.LandmarkScreen

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {w size : Rat} {points : List V}
open Prune.Path (steps)

open Loops.Accuracy (extent)
variable {a : V} {R : Rat} {o : List V} {J : Instance V}


def rate (N : Nat) := (N+1)*(N+1)*(12*(N+1))

def base (I : Instance V) (A : V → Bool) (lam : Rat) (u : V) (w : Rat) : Settings V :=
  ⟨A,lam,extent I w,band I u w,Grid.size I,rate I.vertices.length⟩

omit [DecidableEq V] in
theorem rate_pos (N : Nat) : 0 < rate N :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (Nat.mul_pos (by decide) (Nat.succ_pos _))

omit [DecidableEq V] in
theorem valid_screen (fixed : A x) (pos : 0 ≤ lam) (nn : 0 ≤ w) (I : Instance V)
    (u : V) (points : List V) :
    Valid (screen I x u w points) (base I A lam u w) x := by
  have nz : 0 ≤ extent I w :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) nn
  exact ⟨fixed,pos,Loops.focused_ball I x _ nz
    (fun _ m => of_decide_eq_true (Bool.and_eq_true_iff.mp m).2),rate_pos _⟩

omit [DecidableEq V] in
theorem rate_bound (nn : 0 ≤ w) (q : Nat) (cnt : q ≤ Grid.size I)
    (A : V → Bool) (u : V) (lam : Rat) : (q:Rat)*(base I A lam u w).error I ≤ w := by
  let N := I.vertices.length
  have pp := Rat.natCast_pos.mpr (rate_pos N)
  apply Rat.le_of_mul_le_mul_right _ pp
  change ((q:Rat)*((N:Rat)*extent I w/(rate N:Rat)))*(rate N:Rat) ≤ _
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt pp)]
  have lower : (N:Rat) ≤ (Grid.size I:Rat) := Rat.natCast_le_natCast.mpr (Nat.le_succ N)
  have a := Rat.mul_le_mul_of_nonneg_left lower (Rat.natCast_nonneg (a := q))
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cnt)
    (Rat.natCast_nonneg (a := Grid.size I))
  have nz : 0 ≤ extent I w :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) nn
  rw [← Rat.mul_assoc]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans a b) nz)
  rw [rate,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul]
  change (Grid.size I:Rat)*(Grid.size I:Rat)*((12*(Grid.size I:Rat))*w) ≤
    w*((Grid.size I:Rat)*(Grid.size I:Rat)*(12*(Grid.size I:Rat)))
  grind

def cutoff (n : Nat) := 418*418+2*n

def scale (m n : Nat) := 10000000*m+1000*(2*(cutoff n+1)+2)

end Orienteering.Discount.Landmark
