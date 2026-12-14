import Orienteering.BandPathTotal

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth Growth.Meter Poly Growth.Param Wood Wood.Measure
variable {V : Type} [DecidableEq V] {I : Instance V} {x y : V} {es ds qs : List (V × V)}
  {f : Wood V} {n m k h j : Nat} {top : List (Discount.Block V)}

def eligibleEdge (I : Instance V) (f : Wood V) (x y : V) (e : V × V) : Result Bool :=
  let H := f.links.filter (fun a => decide (a.1 ≠ e.2 ∧ a.2 ≠ e.2))
  let t := complete I H []
  ⟨decide (e.1 = x) && !(decide (t.out.name y = t.out.name e.1)),
    t.work + 9*f.links.length + 6*I.vertices.length + 16⟩

def takeEdge (I : Instance V) (f : Wood V) (x y : V) :=
  let t := first (eligibleEdge I f x y) (oriented f)
  Result.mk t.out (t.work+6*f.links.length+4)

theorem edge_eq (I : Instance V) (f : Wood V) (x y : V) :
    (takeEdge I f x y).out = toward I f x y := by
  simp only [takeEdge,first_out,eligibleEdge,complete_eq]
  rfl

def edgeCost (n : Nat) :=
  spanWork (n+n) (completeCost n+9*n+6*n+16)+2+6*n+4

theorem edge_le (a : I.vertices.length ≤ n) (b : f.links.length ≤ n) (x y : V) :
    (takeEdge I f x y).work ≤ edgeCost n := by
  have len : (oriented f).length ≤ n+n := by
    rw [oriented,List.length_append,List.length_map]
    exact Nat.add_le_add b b
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (select_work len ?_) _) (Nat.mul_le_mul_left _ b)) _
  intro e
  unfold eligibleEdge
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (complete_le a (Nat.zero_le _) (Nat.le_trans (List.length_filter_le ..) b))
    (Nat.mul_le_mul_left _ b)) (Nat.mul_le_mul_left _ a)) _

theorem edge_poly {f : Nat → Nat} (p : Poly f) : Poly (fun n => edgeCost (f n)) := by
  have t := (constant 6).times p
  have q := (((complete_poly p).plus ((constant 9).times p)).plus t).plus (constant 16)
  exact (((span_poly (p.plus p) q).plus (constant 2)).plus t).plus (constant 4)

end Orienteering.Discount.Recovery.Rounding
