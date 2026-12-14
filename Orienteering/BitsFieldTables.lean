import Orienteering.BitsCoreTables

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}

open Growth.Completion.Restricted.Series
open Loops.Accuracy (extent stepSize times)
variable {cfg : Landmarks.Config} {guess : Landmarks.Guess V} {A : V → Bool}
open Calibration
variable {σ : Calibration.Choice}
variable {js : List Job} {H D : Nat} {v : Job}


def fieldTableBits (cfg : Landmarks.Config) (N b l : Nat) :=
  cfg.tableOrder N + tableSize N (times N) + plainBits N b l

def FieldTables (H : Nat) (cfg : Landmarks.Config) (I : Instance V) (a y : V) (R : Rat) :=
  let z := cfg.wholeBook I a y R
  let N := I.vertices.length
  TableInput H z.tasks z.limit z.mesh (times N) ∧
  ∀ x v,
    TableInput H (Loops.coreJobs I a x v R (extent I R)) (extent I R) (stepSize I R) (times N)

theorem Raw.field_tables (h : Raw b I) (cfg : Landmarks.Config) (a y : V) (t : Size l R)
    (le : fieldTableBits cfg I.vertices.length b l ≤ H) : FieldTables H cfg I a y R := by
  unfold fieldTableBits plainBits at le
  have cap := extent_size I t
  have mesh := quantum_size I t
  constructor
  · exact table_input (cfg.book_size I a y R) (h.whole_book cfg a y R)
      cap mesh (by omega) (by omega) (by omega) (by omega)
  intro x v
  have sz := Loops.core_size I a x v R (extent I R) (times I.vertices.length)
  refine table_input (b := b) sz ?_ cap mesh (by omega) (by omega) (by omega) (by omega)
  intro q m
  simp only [Loops.coreJobs,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact (h.focus _ _).muted _
  · exact h

end Orienteering.Bits
