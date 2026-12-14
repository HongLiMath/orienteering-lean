import Orienteering.RecoveryCycleWork

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth.Meter Poly
variable {V E : Type} [DecidableEq V] [DecidableEq E] {I : Instance V}
  {es : List E} {ends : E → V × V} {w f : E → Rat} {z : Discount.State V E}
  {n m k h j a : Nat}

open Growth.Param.Wood.Measure

/-- The sizes of the top list, vertex list and the edge and
weight tables are bounded by n. A block membership test costs j. -/
def wireCost (n j : Nat) := 4*spanWork n (j+8)+20
def readCost (n : Nat) := 6*n+6

def seek (n j : Nat) (I : Instance V) (ends : E → V × V) (z : Discount.State V E) :=
  let p := selectAll (fun e => ⟨openArc z.w e,2*readCost n+5⟩) z.es
  let t := buildCycle (wireCost n j) (wiring I z.top ends) p.out
  let d := t.out.map (fun ds e => if openArc z.w e then readEntries ds e else 0)
  Result.mk d (p.work+t.work+5)

theorem seek_eq (n j : Nat) (I : Instance V) (ends : E → V × V) (z : Discount.State V E) :
    (seek n j I ends z).out = direction (wiring I z.top ends) z.es z.w := by
  simp only [seek,select_out,direction,← cycle_eq (wireCost n j),Option.map_map]
  rfl

def seekCost (n j : Nat) := spanWork n (2*readCost n+5) + cycleCost n (wireCost n j) + 5

theorem seek_le (I : Instance V) (ends : E → V × V) (le : z.es.length ≤ n) (j : Nat) :
    (seek n j I ends z).work ≤ seekCost n j := by
  simp only [seek,select_out]
  unfold seekCost
  refine Nat.add_le_add_right (Nat.add_le_add (select_work le ?_) ?_) _
  · exact fun _ => Nat.le_refl _
  exact cycle_le _ _ (Nat.le_trans (List.length_filter_le ..) le)

theorem seek_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => seekCost (f n) (g n)) := by
  have a := ((constant 6).times p).plus (constant 6)
  have t := ((constant 4).times (span_poly p (q.plus (constant 8)))).plus (constant 20)
  exact ((span_poly p (((constant 2).times a).plus (constant 5))).plus
    (cycle_poly p t)).plus (constant 5)

end Orienteering.Discount.Recovery.Rounding
