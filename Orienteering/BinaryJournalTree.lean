import Orienteering.BinaryPairFlowPoly

namespace Orienteering.Binary

namespace Flow
open Bits Growth
open Discount (Block Zone)
open Forest (AtPeriod Period Journal DescribesRun Flags)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y L lam : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool} {Z : Zone V}
    {es qs us : List (V × V)} {e : V × V}
    {f : Period V} {g : Frame V} {fs : List (Period V)} {gs : List (Frame V)}
    {bs : List (Block V)} {s : Block V}
variable {z : Charge V} {zs : List (Charge V)} {record : Journal V}
variable {R : ZoneTable V}
variable {F : Fees V} {g₀ : V × V → Rat}
variable {Y : TablesForFlow V} {N : Nat}
variable {π : Fraction × Fraction} {θ : Rat × Rat}
    {entries : List (Evaluation.Request V)} {js : List Forest.InputJob}
    {η : Rat}

def treeLinks (fs : List (Period V)) : List (V × V) :=
  fs.filterMap fun f =>
    match f.move.2 with
    | .join x y => some (x,y)
    | .deactivate _ => none

theorem tree_eq (a : Paired (AtPeriod I w) fs gs) : treeLinks fs = Growth.links gs := by
  induction a with
  | nil => rfl
  | @cons x y xs ys e _ ih =>
    simp only [treeLinks,Growth.links,List.filterMap_cons,e.move.event] at *
    cases y.move.2 <;> simp only [ih]

theorem tree_spec (d : DescribesRun I w record (Meter.evaluate I A lam).out)
    (pos : 0 ≤ lam) (e : I.vertices.length ≤ n) :
    treeLinks record.periods = Growth.edges (Meter.evaluate I A lam).out ∧
    (Growth.edges (Meter.evaluate I A lam).out).length ≤ 3*n ∧ record.periods.length ≤ 3*n := by
  have len : (Meter.evaluate I A lam).out.periods.length ≤ 3*n := by
    rw [Meter.evaluate_eq]
    exact Nat.le_trans (Growth.length_bound I A pos) (Nat.mul_le_mul_left 3 e)
  exact ⟨tree_eq d.periods,Nat.le_trans (List.length_filterMap_le ..) len,
    Nat.le_trans (Nat.le_of_eq d.periods.length) len⟩
end Flow

end Orienteering.Binary
