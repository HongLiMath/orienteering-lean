import Orienteering.PrefixBound

/-! General endpoints and unrestricted finite metrics. The output and
network size bounds are separate from the cost of filling prefix tables. -/
namespace Orienteering.General
open Grid Program Strip
variable {V : Type} (I : Instance V) [DecidableEq V]

def D : Builder V := network I (Prefix.pool I)

theorem records : Program.Records I (D I) (size I) :=
  Strip.records (Prefix.serves I)

def output (s t : V) (B : Rat) := Program.solve I (D I) (size I) s t B

/-- All nonempty feasible instances with prescribed endpoints,
including coincident endpoints. No oracle or records argument. -/
theorem performance (metric : ∀ x y, x ≠ y → 0 < I.d x y)
    (s t : V) (B : Rat) (feasible : I.d s t ≤ B) :
    length I s t (output I s t B) ≤ B ∧ optimum I s t B ≤ 2 * reward I s t (output I s t B) :=
  Program.main_of_records I (D I) (size I) metric (Nat.le_refl _) (records I) s t B feasible

theorem lists (metric : ∀ x y, x ≠ y → 0 < I.d x y) :
    Covers I (walks (family I (D I) (size I))) :=
  quota_of_records I (D I) (size I) metric (Nat.le_refl _) (records I)

def m (N : Nat) := networkBound N (Prefix.width (N+1)+1) N
theorem size_bound : NetworkSize I (D I) (m I.vertices.length) :=
  network_size I _ (Prefix.pool_size I)

theorem scans {a b : V} (ne : a ≠ b) :
    Program.scans (family I (D I) (size I) a b) ≤
      graphCount I.vertices.length * scanBound (size I) (m I.vertices.length) :=
  query_scans I _ (Nat.le_refl _) (size_bound I) ne

end Orienteering.General
