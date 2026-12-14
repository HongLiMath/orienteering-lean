import Orienteering.RecoveryTariff

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth.Meter Poly
variable {V E : Type} [DecidableEq V] [DecidableEq E] {I : Instance V}
  {es : List E} {ends : E → V × V} {w f : E → Rat} {z : Discount.State V E}
  {n m k h j a : Nat}

open Growth.Param.Wood.Measure

def findBlock (n j : Nat) (ends : E → V × V) (z : Discount.State V E) :=
  first (fun b => ⟨decide (mass ends z.es z.w b = 2),massCost n j+4⟩) z.bs

omit [DecidableEq V] [DecidableEq E] in
theorem find_eq (n j : Nat) (ends : E → V × V) (z : Discount.State V E) :
    (findBlock n j ends z).out = Discount.State.threshold ends z := by
  rw [findBlock,first_out]; rfl

omit [DecidableEq V] [DecidableEq E] in
theorem find_le (ends : E → V × V) (h : z.bs.length ≤ n) (j : Nat) :
    (findBlock n j ends z).work ≤ findCost n j := by
  unfold findCost
  refine Nat.add_le_add_right (select_work h ?_) _
  exact fun _ => Nat.le_refl _

def advanceOne (n j : Nat) (I : Instance V) (ends : E → V × V) (f : E → Rat)
    (z : Discount.State V E) : Result (Option (Discount.State V E)) :=
  let b := findBlock n j ends z
  match b.out with
  | some r => ⟨some (Discount.State.shrink I ends z r),b.work+contractCost n j+6⟩
  | none =>
    let d := seek n j I ends z
    ⟨d.out.map (Discount.State.move ends f z), b.work+d.work+moveCost n j+10⟩

theorem advance_eq (n j : Nat) (I : Instance V) (ends : E → V × V) (f : E → Rat)
    (z : Discount.State V E) :
    (advanceOne n j I ends f z).out = Discount.State.next I ends f z := by
  simp only [advanceOne,find_eq,seek_eq,Discount.State.next]
  cases Discount.State.threshold ends z <;> rfl

theorem advance_le (I : Instance V) (ends : E → V × V) (f : E → Rat)
    (a : z.bs.length ≤ n) (b : z.es.length ≤ n) (j : Nat) :
    (advanceOne n j I ends f z).work ≤ stepCost n j := by
  have u := find_le ends a j
  have v := seek_le I ends b j
  simp only [advanceOne,stepCost]
  split <;> dsimp only <;> omega

end Orienteering.Discount.Recovery.Rounding
