import Orienteering.BandMissing

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Program
variable [DecidableEq V]

def extraSlots : Nat := 1073741822
def radiusFactor := widthFor (extraSlots/2+1)
def chosen := scales (extraSlots+3) (variationFactor radiusFactor) 16777216

def engine (I : Instance V) := chosen.windowBuilder I
def search (I : Instance V) := Program.solve I (engine I) (Grid.size I)

/-- This description of the outstanding case is used only in the proof.
It involves a comparison which is not supplied to engine. -/
def Outstanding (I : Instance V) :=
  ∃ a b, a ≠ b ∧ ∃ o, (route a b o).Nodup ∧ ¬ Grid.Forward I a a b o ∧
    ∃ R, Grid.Maximum I a (Grid.pairs (route a b o)) R ∧
      AllLight I a R radiusFactor chosen.fineDepth (route a b o) ∧
      chosen.Unpaid I a R (route a b o) ∧ ¬ AtPath I (engine I) a b o R

theorem records_or_outstanding (I : Instance V) :
    Program.Records I (engine I) (Grid.size I) ∨ Outstanding I := by
  by_cases fail : Outstanding I
  · exact .inr fail
  left
  apply chosen.records_from_deficits (Nat.le_refl _) (by decide) (Nat.le_refl _)
  intro a b ne o nd back R rad light unpaid
  exact Classical.byContradiction fun bad =>
    fail ⟨a,b,ne,o,nd,back,R,rad,light,unpaid,bad⟩

theorem performance_or_outstanding (I : Instance V)
    (metric : ∀ x y, x ≠ y → 0 < I.d x y) (a b : V) (B : Rat) (hB : I.d a b ≤ B) :
    (length I a b (search I a b B) ≤ B ∧
      optimum I a b B ≤ 2 * reward I a b (search I a b B)) ∨ Outstanding I := by
  rcases records_or_outstanding I with done|miss
  · exact .inl (Program.main_of_records I _ _ metric (Nat.le_refl _) done a b B hB)
  exact .inr miss

theorem uniform_scans :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (a b : V) (B : Rat),
      chosen.combinedScans I a b B ≤ C*(I.vertices.length+1)^d :=
  chosen.uniform_combined

end Orienteering.Discount.Carve.Band
