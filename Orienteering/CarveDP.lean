import Orienteering.CarveNetwork
import Orienteering.FixedCosts

namespace Orienteering.Program
open DP
variable {V : Type} (I : Instance V) (D : Builder V)

/-- The dynamic program's comparisons only depend on the numbers of
states and edges. The sizes of the emitted lists matter separately. -/
def Counts (m : Nat) : Prop :=
  ∀ a b, a ≠ b → ∀ R ∈ Grid.radii I, (D a b R).sink ≤ m ∧ (D a b R).arcs.length ≤ m

variable [DecidableEq V] {n m : Nat} {a b : V} {g : Graph V}

theorem dimensions_of_counts (hn : Grid.size I ≤ n) (sz : Counts I D m) (ne : a ≠ b)
    (hg : g ∈ family I D n a b) :
    g.sink ≤ n+m ∧ g.edges.length ≤ passBound n m := by
  rcases List.mem_append.mp hg with inc | back
  · obtain ⟨h,_,rfl⟩ := List.mem_map.mp inc
    refine ⟨Nat.le_trans hn (Nat.le_add_right _ _),?_⟩
    · have plus := Nat.add_le_add_right hn 1
      exact Nat.le_trans (Grid.schedule_size I a b h)
        (Nat.le_trans (Nat.mul_le_mul hn (Nat.mul_le_mul plus plus)) (Nat.le_add_right _ _))

  · obtain ⟨R,hr,guess⟩ := List.mem_flatMap.mp back
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp guess
    obtain ⟨s,c⟩ := sz a b ne R hr
    refine ⟨Nat.le_trans s (Nat.le_add_left _ _),?_⟩
    · exact Nat.le_trans (schedule_size _ _ _)
        (Nat.le_trans (Nat.mul_le_mul_left _ c) (Nat.le_add_left _ _))

theorem scans_of_counts (hn : Grid.size I ≤ n) (sz : Counts I D m) (ne : a ≠ b)
    (hg : g ∈ family I D n a b) :
    allScans g ≤ scanBound n m := by
  obtain ⟨sink,edges⟩ := dimensions_of_counts I D hn sz ne hg
  have col := Nat.add_le_add_right ((sizes I D n hn a b ne).2 g hg) 1
  have K : cells g ≤ cellBound n m := Nat.mul_le_mul (Nat.add_le_add_right sink _) col
  exact Nat.le_trans (allScans_le g)
      (Nat.add_le_add (Nat.mul_le_mul edges (Nat.add_le_add K
        (Nat.mul_le_mul K (Nat.add_le_add K K)))) (Nat.mul_le_mul col K))

theorem query_bound (hn : Grid.size I ≤ n) (sz : Counts I D m) (ne : a ≠ b) :
    scans (family I D n a b) ≤ graphCount I.vertices.length * scanBound n m := by
  have sum : ∀ gs : List (Graph V), (∀ g ∈ gs, allScans g ≤ scanBound n m) →
      scans gs ≤ gs.length * scanBound n m := by
    intro gs
    induction gs with
    | nil => simp [scans]
    | cons g gs ih =>
      intro each
      obtain ⟨h,rest⟩ := List.forall_mem_cons.mp each
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add h (ih rest)
  exact Nat.le_trans (sum _ (fun _ hg => scans_of_counts I D hn sz ne hg))
    (Nat.mul_le_mul_right _ ((sizes I D n hn a b ne).1))

open Poly
def inspectionsFor (f : Nat → Nat) (N : Nat) :=
  graphCount N * scanBound (N+1) (f N)

theorem inspections_poly {f : Nat → Nat} (h : Poly f) : Poly (inspectionsFor f) := by
  have k : Poly (fun n => cellBound (n+1) (f n)) :=
    ((succ.plus h).plus (constant 1)).times cols
  have p : Poly (fun n => passBound (n+1) (f n)) := by
    have l := succ.plus (constant 1)
    exact (succ.times (l.times l)).plus (((constant 2).times succ).times h)
  exact graphs.times ((p.times (k.plus (k.times (k.plus k)))).plus (cols.times k))

end Orienteering.Program
