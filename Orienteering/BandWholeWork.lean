import Orienteering.BandWholeSize

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

open Poly Refine

def runWork (I : Instance V) (x y : V) (M : V → Bool) (h m : Nat)
    (ds : List (V × V)) :=
  let J := focused I x M
  let B := mark x y x y ds
  let Z := zoneOf M B
  1 + ds.length + if ds.all Z.inside then
    Param.visits (fun l => 1 + effort J x B Z ds h l +
      (atPrice I x y M h ds l).length) (rates J B x m)
  else 0

theorem run_le (M : V → Bool) (acc : 0 < h) (mem : ds ∈ demands I x y k) :
    runWork I x y M h m ds ≤ singleBound k h m I.vertices.length := by
  let J := focused I x M
  let B := mark x y x y ds
  let Z := zoneOf M B
  have le := demand_width mem
  unfold runWork singleBound
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add_left le 1) ?_
  by_cases test : ds.all Z.inside
  · rw [if_pos test]
    have count : (rates J B x m).length ≤ Precision.limitCount I.vertices.length (m+1) := by
      apply Precision.limit_count
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ count)
    intro l ml
    have pos := nonneg_rates J B x ml
    have ok : Z.Legal ds := List.all_eq_true.mp test
    have up := effort_le (J:=J) (mark_start x y x y ds) pos acc ok le
    exact Nat.add_le_add (Nat.add_le_add_left up 1) (at_le I x y M h ds pos)
  rw [if_neg test]
  exact Nat.zero_le _

def scan (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :=
  let m := ticks I.vertices.length
  generation I k + Param.visits (runWork I x y (disk I x (beta R)) (m+1) m)
    (demands I x y k) + Boundary.scan I a R x y k

def scanBound (k n : Nat) :=
  generationBound k n + Refine.listBound (n*n) k * singleBound k (ticks n+1) (ticks n) n +
    Boundary.scanBound k n

theorem scan_le (I : Instance V) (a : V) (R : Rat) (x y : V) (k : Nat) :
    scan I a R x y k ≤ scanBound k I.vertices.length := by
  refine Nat.add_le_add (Nat.add_le_add (generation_le I k) ?_) (Boundary.scan_le I a R x y k)
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (demand_count I x y k))
  exact fun _ mem => run_le _ (Nat.succ_pos _) mem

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
  exact ((generation_poly k).plus
    ((Refine.list_poly (n.times n) k).times unit)).plus (Boundary.scan_poly k)

end Whole

end Orienteering.Discount.Carve.Band.Boundary
