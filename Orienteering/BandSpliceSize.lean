import Orienteering.BandSpliceOrder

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

theorem pair_size (I : Instance V) (x y : V) (M : V → Bool) (h : Nat)
    (ds : Pairs V) (r : Rat) (pos : 0 ≤ l) :
    let n := I.vertices.length
    (atPair I x y M h ds (l,r)).length ≤ n*(n*n) := by
  intro n
  let J := focused I x M
  let A := mark x y x y ds
  let Z := zoneOf M A
  let H := arcs (solve J x A l Z ds h)
  let H' := arcs (solve J x A r Z ds h)
  unfold atPair
  dsimp only
  rw [List.length_map]
  refine Nat.le_trans (many_bound _ _ ?_) (Nat.mul_le_mul_right _ (List.length_filter_le ..))
  intro u mu
  exact Nat.le_trans (loop_size J (mark_start x y x y ds) (List.mem_filter.mp mu).2 pos y H
    (order J x y A H H' r)) (Nat.mul_le_mul_right _ (order_size ..))

omit [DecidableEq V] in
theorem ends {ls : List Rat} (adj : Consecutive ls l r) : l ∈ ls ∧ r ∈ ls := by
  obtain ⟨a,b,rfl⟩ := adj
  simp

theorem series_size (I : Instance V) (x y : V) (M : V → Bool) (h m : Nat) (ds : Pairs V) :
    let n := I.vertices.length
    (series I x y M h m ds).length ≤ Precision.limitCount n (m+1) * (n*(n*n)) := by
  intro n
  let J := focused I x M
  let A := mark x y x y ds
  have size : (rates J A x m).length ≤ Precision.limitCount n (m+1) := by
    apply Precision.limit_count
  unfold series
  dsimp only
  split
  · refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ (Nat.le_trans (neighbor_length _) size))
    rintro ⟨i,j⟩ mem
    exact pair_size I x y M h ds j (nonneg_rates J A x (ends (neighbor_pair.mp mem)).1)
  exact Nat.zero_le _

def bound (k n : Nat) :=
  Refine.listBound (n*n) k * (Precision.limitCount n (ticks n+1) * (n*(n*n)))

theorem bound_poly (k : Nat) : Poly (bound k) := by
  have n := Poly.input
  have cap := Precision.limit_poly (ticks_poly.plus (Poly.constant 1))
  exact (Refine.list_poly (n.times n) k).times (cap.times (n.times (n.times n)))

theorem schedule_le (I : Instance V) (x y : V) (R : Rat) (k : Nat) :
    (schedule I x y R k).length ≤ bound k I.vertices.length := by
  unfold schedule
  dsimp only
  rw [List.length_map]
  exact Nat.le_trans (flat_size (fun ds _ => series_size I x y _ _ _ ds))
    (Nat.mul_le_mul_right _ (demand_count I x y k))

theorem schedule_short (mem : xs ∈ schedule I x y R k) :
    xs.length ≤ I.vertices.length := by
  obtain ⟨us,_,rfl⟩ := List.mem_map.mp mem
  exact nodup_bound _ _ (tidy_proper x y us).1 (fun {_} _ => I.complete _)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
