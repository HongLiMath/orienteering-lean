import Orienteering.BandSpliceWork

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

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep

open Refine Poly

def runWork (I : Instance V) (x y : V) (M : V → Bool) (h m : Nat) (ds : Pairs V) :=
  let J := focused I x M
  let A := mark x y x y ds
  1 + ds.length + if ds.all (zoneOf M A).inside then
    Param.visits (pairWork I x y M h ds) (neighbors (rates J A x m))
  else 0

def rowBound (k h m n : Nat) := 1+(2*k+1) + Precision.limitCount n (m+1)*pairBound k h n

theorem run_le (M : V → Bool) (acc : 0 < h) (mem : ds ∈ demands I x y k) :
    runWork I x y M h m ds ≤ rowBound k h m I.vertices.length := by
  let J := focused I x M
  let B := mark x y x y ds
  let Z := zoneOf M B
  have le := demand_width mem
  unfold runWork rowBound
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add_left le 1) ?_
  by_cases test : ds.all Z.inside
  · rw [if_pos test]
    have count : (rates J B x m).length ≤ Precision.limitCount I.vertices.length (m+1) := by
      apply Precision.limit_count
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Nat.le_trans (neighbor_length _) count))
    rintro ⟨l,r⟩ ml
    obtain ⟨a,b⟩ := ends (neighbor_pair.mp ml)
    exact work_pair (List.all_eq_true.mp test) acc le
      (nonneg_rates J B x a) (nonneg_rates J B x b) I
  rw [if_neg test]
  exact Nat.zero_le _

def scan (I : Instance V) (x y : V) (R : Rat) (k : Nat) :=
  let m := ticks I.vertices.length
  generation I k + Param.visits (runWork I x y (disk I x (beta R)) (m+1) m) (demands I x y k)

def scanBound (k n : Nat) :=
  generationBound k n + Refine.listBound (n*n) k * rowBound k (ticks n+1) (ticks n) n

theorem scan_le (I : Instance V) (x y : V) (R : Rat) (k : Nat) :
    scan I x y R k ≤ scanBound k I.vertices.length := by
  refine Nat.add_le_add (generation_le I k) ?_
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
  have u := (constant 1).plus big
  have t := (big.plus n).plus (constant 2)
  have per := ((constant 1).plus t).plus t
  have p : Poly (fun n => pairBound k (ticks n+1) n) :=
    (((((u.plus big).plus (n.times u)).plus n).plus (n.times (n.times per)))).plus (n.times (n.times n))
  have j : Poly (fun n => rowBound k (ticks n+1) (ticks n) n) :=
    (constant (1+(2*k+1))).plus ((Precision.limit_poly r).times p)
  exact (generation_poly k).plus ((Refine.list_poly (n.times n) k).times j)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
