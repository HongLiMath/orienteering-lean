import Orienteering.PriceNarrow

namespace Orienteering.Growth.Param.PriceGrid
open Meter Poly
variable {V : Type} [DecidableEq V] {I : Instance V} {b : Board V}
  {A : V → Bool} {t l h r : Rat} {e : Test V} {k m n j : Nat} {w : Range}

/-- The two executions are shared across all pairs of terms. Each pair
uses four table reads, two differences and one root computation. -/
def stepAt (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (w : Range) (k : Nat) :
    Result Range :=
  let p := runTo I A t k (firstPoint w)
  let q := runTo I A t k (secondPoint w)
  let rs := intercepts I w p.out q.out
  let a := scan I A t e w rs
  ⟨a.out,p.work+q.work+32*(allTerms I).length+
    rs.length*(64*I.vertices.length+80)+a.work+24⟩

def stepCost (n : Nat) :=
  runCost n+runCost n+32*termCount n+(termCount n*termCount n)*(64*n+80)+
    ((termCount n*termCount n)*(queryCost n+12)+2)+24

theorem stepAt_eq (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (w : Range) (k : Nat) :
    (stepAt I A t e w k).out = refineRange I (ask I A t e) w (execute I A t k) := by
  simp only [stepAt,scan_eq,runTo_eq,refineRange]

theorem stepAt_le (pos : 0 ≤ w.low) (ok : Brackets (ask I A t e) w)
    (cap : k ≤ 3*I.vertices.length) :
    (stepAt I A t e w k).work ≤ stepCost I.vertices.length := by
  obtain ⟨u,v,_⟩ := interior ok.lt
  have p := runTo_le A t (Rat.le_trans pos (Rat.le_of_lt u.1)) cap
  have q := runTo_le A t (Rat.le_trans pos (Rat.le_of_lt v.1)) cap
  have size := Nat.le_refl I.vertices.length
  have rs := comparisons (I := I) size w
    (runTo I A t k (firstPoint w)).out (runTo I A t k (secondPoint w)).out
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p q)
      (Nat.mul_le_mul_left 32 (term_count (I := I) size))) (Nat.mul_le_mul_right _ rs))
    (Nat.le_trans (scan_le pos ok _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ rs) 2))) 24

theorem stepCost_poly : Poly stepCost := by
  have pairs := term_poly.times term_poly
  exact ((((runCost_poly.plus runCost_poly).plus ((constant 32).times term_poly)).plus
    (pairs.times (((constant 64).times input).plus (constant 80)))).plus
    ((pairs.times (queryCost_poly.plus (constant 12))).plus (constant 2))).plus (constant 24)

end Orienteering.Growth.Param.PriceGrid
