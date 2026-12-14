import Orienteering.RecoveryCollect

namespace Orienteering.Discount.Recovery.Pairing
open DP Growth Growth.Meter Poly
variable {V : Type} [DecidableEq V] {x y : V} {es ds qs : List (V × V)}
  {src dst : List V} {n m k h : Nat}

def pair (es qs : List (V × V)) :=
  let z := collect es (qs.map Prod.snd) (qs.map Prod.fst)
  Growth.Meter.Result.mk z.out (z.work+6*qs.length+3)

theorem pair_eq (es qs : List (V × V)) :
    (pair es qs).out = pairPaths es qs := collect_eq .. 

def cost (n k : Nat) := k*oneCost n k+1+6*k+3

theorem pair_le (a : qs.length ≤ k) (b : es.length ≤ n) :
    (pair es qs).work ≤ cost n k := by
  have d : (qs.map Prod.snd).length ≤ k := by rw [List.length_map]; exact a
  have h := collect_le d b (qs.map Prod.fst)
  rw [List.length_map] at h
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right _ a) 1))
    (Nat.mul_le_mul_left _ a)) _

theorem cost_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => cost (f n) (g n)) := by
  have s := (((constant 6).times q).plus ((constant 14).times p)).plus (constant 24)
  have i := p.plus (constant 1)
  have t := (i.times s).plus (constant 3)
  have u := (i.times (((constant 11).times i).plus (constant 16))).plus (constant 1)
  have each := (((t.plus u).plus p).plus ((constant 5).times q)).plus (constant 10)
  exact (((q.times each).plus (constant 1)).plus ((constant 6).times q)).plus (constant 3)

end Orienteering.Discount.Recovery.Pairing
