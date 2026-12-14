import Orienteering.BandSpliceEmit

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
namespace Metered
open Refine Poly

/-- Replacing the generator of the intermediate sets by the timed
one leaves the input to the walk recovery procedure unchanged. -/
theorem same_step (J : Instance V) (x y : V) (B : V → Bool) (l : Rat) (p : Pairs V × Pairs V) :
    let b := plan J (J.d x) x y [] 0 [] p.1
    let fs := (Growth.run J B l).periods
    ((run J B l p).out.map fun d => b.choose J d.1 (real J p.1 fs d.1)) =
      step J x y B l p.1 p.2 := by
  intro b fs
  rw [run_eq J x y]
  rfl

def pair (I : Instance V) (x y : V) (M : V → Bool) (h : Nat)
    (ds : Pairs V) (w : Rat × Rat) :=
  let J := focused I x M
  let B := mark x y x y ds
  let Z := zoneOf M B
  let H := arcs (solve J x B w.1 Z ds h)
  let K := arcs (solve J x B w.2 Z ds h)
  let vs := order J x y B H K w.2
  Param.visits (fun u => Param.visits (fun p => (emit J x y B w.1 p).work)
    (loop H u vs)) (I.vertices.filter B)

def capPair (k h n : Nat) := n*(n*emitCost (effortBound k h n) n)

theorem cap_pair (legal : (zoneOf M (mark x y x y ds)).Legal ds)
    (acc : 0 < h) (cap : ds.length ≤ 2*k+1)
    (lp : 0 ≤ l) (r : Rat) (I : Instance V) :
    pair I x y M h ds (l,r) ≤ capPair k h I.vertices.length := by
  let J := focused I x M
  let B := mark x y x y ds
  let Z := zoneOf M B
  let H := arcs (solve J x B l Z ds h)
  let K := arcs (solve J x B r Z ds h)
  let vs := order J x y B H K r
  have left := effort_le (J:=J) (mark_start x y x y ds) lp acc legal cap
  have arcs : H.length ≤ effortBound k h I.vertices.length := by
    refine Nat.le_trans ?_ left
    unfold effort
    dsimp only
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)
  have len : vs.length ≤ I.vertices.length := order_size ..
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (List.length_filter_le ..))
  intro u _
  have size : (loop H u vs).length ≤ I.vertices.length := by rw [loop_length]; exact len
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ size)
  exact fun p mp => emit_le lp J x y B (loop_inspect arcs len mp)

def row (I : Instance V) (x y : V) (M : V → Bool) (m : Nat) (ds : Pairs V) :=
  let J := focused I x M
  let A := mark x y x y ds
  if ds.all (zoneOf M A).inside then
    Param.visits (pair I x y M (m+1) ds) (neighbors (rates J A x m))
  else 0

def capRow (k m n : Nat) := Precision.limitCount n (m+1) * capPair k (m+1) n

theorem cap_row (M : V → Bool) (m : Nat) (mem : ds ∈ demands I x y k) :
    row I x y M m ds ≤ capRow k m I.vertices.length := by
  let J := focused I x M
  let B := mark x y x y ds
  let Z := zoneOf M B
  unfold row capRow
  dsimp only
  by_cases test : ds.all Z.inside
  · rw [if_pos test]
    have count : (rates J B x m).length ≤ Precision.limitCount I.vertices.length (m+1) := by
      apply Precision.limit_count
    refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Nat.le_trans (neighbor_length _) count))
    rintro ⟨l,r⟩ ml
    have a := (ends (neighbor_pair.mp ml)).1
    exact cap_pair (List.all_eq_true.mp test) (Nat.succ_pos _) (demand_width mem)
      (nonneg_rates J B x a) r I
  rw [if_neg test]
  exact Nat.zero_le _

def allRows (I : Instance V) (x y : V) (R : Rat) (k : Nat) :=
  Param.visits (row I x y (disk I x (beta R)) (ticks I.vertices.length)) (demands I x y k)

def rowsCost (k n : Nat) := Refine.listBound (n*n) k * capRow k (ticks n) n

theorem all_le (I : Instance V) (x y : V) (R : Rat) (k : Nat) :
    allRows I x y R k ≤ rowsCost k I.vertices.length := by
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (demand_count I x y k))
  exact fun _ mem => cap_row _ _ mem

theorem rows_poly (k : Nat) : Poly (rowsCost k) := by
  have n := Poly.input
  have r := ticks_poly.plus (constant 1)
  have e := (constant (2*k+1)).times Poly.succ
  have w := e.plus (constant 2)
  have it := r.times (r.times (w.times w))
  have g := (constant 3).times n
  have big : Poly (fun n => effortBound k (ticks n+1) n) :=
    (it.plus ((it.times e).plus ((g.times n).times n))).plus g
  exact (Refine.list_poly (n.times n) k).times
    ((Precision.limit_poly r).times (n.times (n.times (emit_poly big))))

end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
