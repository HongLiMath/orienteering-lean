import Orienteering.RecoveryRounds

namespace Orienteering.Discount.Recovery
open DP Growth Poly Growth.Meter Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {n m k j : Nat} {xs : List V} {H es : Pairs V} {c : V × V → Rat}
namespace Fraction
variable {K : Rat} {ps : Prices V} {bs : List (Discount.Block V)}

/-- Compute the concatenated response list passed to integralize. -/
def compute (I : Instance V) (c : V × V → Rat) (j m : Nat)
    (bs : List (Discount.Block V)) (qs : Pairs V) (p : Nat) :=
  let n := I.vertices.length
  let t := run I c qs n j m (ceilingRate qs n p) (initial bs) (iterations qs n p)
  Result.mk t.out (t.work+5*bs.length+qs.length+n+20)

theorem compute_eq (I : Instance V) (c : V × V → Rat) (j m : Nat)
    (bs : List (Discount.Block V)) (qs : Pairs V) (p : Nat) :
    (compute I c j m bs qs p).out = fractional I c bs qs I.vertices.length p :=
  run_eq ..

def count (n k p : Nat) := p*(p*((k*(n+1)+2)*(k*(n+1)+2)))

def budget (n j m k p : Nat) := count n k p * roundCost n j m k + 1 + 5*m+k+n+20

theorem compute_le (c : V × V → Rat) (j p : Nat) (len : H.length ≤ k) (sz : bs.length ≤ m) :
    (compute I c j m bs H p).work ≤ budget I.vertices.length j m k p := by
  let n := I.vertices.length
  have w := Nat.add_le_add_right (Nat.mul_le_mul_right (n+1) len) 2
  have it : iterations H n p ≤ count n k p :=
    Nat.mul_le_mul_left p (Nat.mul_le_mul_left p (Nat.mul_le_mul w w))
  have cap : (initial bs).length ≤ m := by rw [initial,List.length_map]; exact sz
  have r := run_le c (ceilingRate H n p) j (Nat.le_refl I.vertices.length) len cap
    (iterations H n p)
  have h := Nat.le_trans r (Nat.add_le_add_right (Nat.mul_le_mul_right _ it) _)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add h (Nat.mul_le_mul_left _ sz)) len) _) _

theorem budget_poly {a b f g : Nat → Nat} (q : Poly a) (s : Poly b)
    (v : Poly f) (r : Poly g) : Poly (fun n => budget n (a n) (b n) (f n) (g n)) := by
  have w := v.times Poly.succ
  have step := w.plus (constant 2)
  have it := r.times (r.times (step.times step))
  have t := (constant 2).times q
  have arc := (q.plus (constant 4)).plus (s.times (t.plus (constant 12)))
  have price := (s.times (((w.times (t.plus (constant 7))).plus (constant 1)).plus
    (constant 11))).plus (constant 1)
  have cost := (((send_poly input v arc).plus price).plus ((constant 2).times w)).plus (constant 8)
  exact (((((it.times cost).plus (constant 1)).plus ((constant 5).times s)).plus v).plus input).plus
    (constant 20)

end Fraction
end Orienteering.Discount.Recovery
