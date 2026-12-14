import Orienteering.RecoveryCycle

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth.Meter Poly
variable {V E : Type} [DecidableEq V] [DecidableEq E] {I : Instance V}
  {es : List E} {ends : E → V × V} {w f : E → Rat} {z : Discount.State V E}
  {n m k h j a : Nat}

def cycleStep (n k : Nat) := 2*k+14+n*perEdge n k

theorem build_le (ends : E → V × V) (size : es.length ≤ n)
    (calls : j+8*es.length ≤ k) :
    (buildCycle j ends es).work ≤ es.length*cycleStep n k+1 := by
  induction es generalizing j ends with
  | nil => simp [buildCycle]
  | cons e es ih =>
    rw [List.length_cons] at size calls
    have jk : j ≤ k := by omega
    have tail := ih (j:=j+8) (contract ends (ends e).1 (ends e).2) (by omega) (by omega)
    have mul := Nat.mul_le_mul (show es.length ≤ n by omega)
      (show perEdge es.length j ≤ perEdge n k by unfold perEdge; omega)
    rw [buildCycle,List.length_cons,Nat.succ_mul es.length (cycleStep n k)]
    dsimp only
    split <;> dsimp only <;> unfold cycleStep at * <;> omega

def cycleCost (n j : Nat) := n*cycleStep n (j+8*n)+1

theorem cycle_le (ends : E → V × V) (j : Nat) (size : es.length ≤ n) :
    (buildCycle j ends es).work ≤ cycleCost n j :=
  Nat.le_trans (build_le ends size (Nat.add_le_add_left (Nat.mul_le_mul_left 8 size) j))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) 1)

theorem cycle_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => cycleCost (f n) (g n)) := by
  have j := q.plus ((constant 8).times p)
  have u := (j.plus ((constant 16).times p)).plus (constant 38)
  exact (p.times ((((constant 2).times j).plus (constant 14)).plus (p.times u))).plus (constant 1)

end Orienteering.Discount.Recovery.Rounding
