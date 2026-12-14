import Orienteering.RecoveryLabels
import Orienteering.FractionalCost

namespace Orienteering.Discount.Recovery
open DP Growth Poly Growth.Meter Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {n m k j : Nat} {xs : List V} {H es : Pairs V} {c : V × V → Rat}
namespace Fraction
variable {K : Rat} {ps : Prices V} {bs : List (Discount.Block V)}

/-- Run one table calculation per demand, retaining the exact ordering
of the response. The cost j accounts for a call to the supplied arc cost. -/
def send (I : Instance V) (c : V × V → Rat) (j n : Nat) : Pairs V → Result (Pairs V)
  | [] => ⟨[],1⟩
  | (x,y)::qs =>
    let u := solve I c j y n x
    let v := send I c j n qs
    ⟨u.out ++ v.out, u.work+v.work+2*u.out.length+6⟩

theorem send_eq (I : Instance V) (c : V × V → Rat) (j n : Nat) (qs : Pairs V) :
    (send I c j n qs).out = routeAll I c n qs := by
  induction qs with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [send,routeAll,List.flatMap_cons]
    dsimp only [solve]
    rw [solve_eq,ih]
    rfl

def sendCost (n k j : Nat) := k*(solveCost n j + 2*(n+1) + 6)+1

theorem send_le (c : V × V → Rat) (j : Nat) (hi : I.vertices.length ≤ n)
    (le : H.length ≤ k) :
    (send I c j n H).work ≤ sendCost n k j := by
  refine Nat.le_trans (m:=sendCost n H.length j) ?_
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  clear le
  induction H with
  | nil => simp [send,sendCost]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have h := solve_le c j x y hi (Nat.le_refl n)
    have s : (solve I c j y n x).out.length ≤ n+1 := by
      unfold solve
      dsimp only
      rw [solve_eq]
      exact (solve_spec ..).2
    simp only [send, sendCost, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

theorem send_poly {a b f : Nat → Nat} (p : Poly a) (q : Poly b) (r : Poly f) :
    Poly (fun n => sendCost (a n) (b n) (f n)) :=
  (q.times (((solve_poly p r).plus ((constant 2).times (p.plus (constant 1)))).plus
    (constant 6))).plus (constant 1)

end Fraction
end Orienteering.Discount.Recovery
