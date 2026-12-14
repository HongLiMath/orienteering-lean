import Orienteering.BandFlowWork

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
open Poly Refine

def scan (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  if pos : 0 < R then
    let m := ticks I.vertices.length
    Param.visits (fun e : V × V => generation I k +
      Param.visits (singleWork I a x y e.1 e.2 (beta R) (beta_small pos).1 (m+1) m)
        (demands I e.1 e.2 k)) (pairsOf I.vertices I.vertices)
  else 0

def scanBound (k n : Nat) :=
  n*n*(generationBound k n + Refine.listBound (n*n) k *
    singleBound k (ticks n+1) (ticks n) n)

theorem scan_le (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    scan I a R x y k ≤ scanBound k I.vertices.length := by
  rw [scan]
  split
  · refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq (pairs_size ..)))
    intro e _
    apply Nat.add_le_add (generation_le I k)
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (demand_count I e.1 e.2 k))
    exact fun _ mem => single_le a x y _ (Nat.succ_pos _) mem
  exact Nat.zero_le _

theorem scan_poly (k : Nat) : Poly (scanBound k) := by
  have n := Poly.input
  have r := ticks_poly.plus (constant 1)
  have e := (constant (2*k+1)).times Poly.succ
  have w := e.plus (constant 2)
  have it := r.times (r.times (w.times w))
  have g := (constant 3).times n
  have big : Poly (fun n => effortBound k (ticks n+1) n) :=
    (it.plus ((it.times e).plus ((g.times n).times n))).plus g
  have unit : Poly (fun n => singleBound k (ticks n+1) (ticks n) n) :=
    (constant (1+(2*k+1))).plus ((Precision.limit_poly r).times
      (((constant 1).plus big).plus ((g.times n).plus (constant 1))))
  exact (n.times n).times ((generation_poly k).plus
    ((Refine.list_poly (n.times n) k).times unit))

theorem uniform_scan (k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V)
      (a : V) (R : Rat) (x y : V), scan I a R x y k ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,p⟩ := scan_poly k
  exact ⟨C,d,fun _ _ I a R x y => Nat.le_trans (scan_le I a R x y k) (p _)⟩

end Orienteering.Discount.Carve.Band.Boundary
