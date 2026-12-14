import Orienteering.BinaryBatch

namespace Orienteering.Binary

open Bits
variable {V : Type} {k n m i j d : Nat} {x y : Row V} {p q : DP.Entry V}
  {rs : List (Row V)} {ps : List (DP.Entry V)} {e : DP.Arc V} {z : Arc V}
  {es : List (DP.Arc V)} {zs : List (Arc V)} {g : DP.Graph V}

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {I : Instance V} {a y₀ : V} [DecidableEq V] {b : Nat} {σ : Calibration.Choice}


/-- A graph batch is the interface between graph construction
and the binary evaluation of one arm of a pivot. -/
def graphs (I : Instance V) (s t : V) :=
  (Evaluation.generate I (produce Calibration.choice I) s t).out

def armCost (N b : Nat) :=
  batchCost (outerWidth Calibration.choice N b) (outerRoom Calibration.choice N)
    (Program.graphCount N)

def armCount (N : Nat) :=
  Program.graphCount N * (outerRoom Calibration.choice N+1)

theorem arm_spec (h : Raw b I) (ne : a ≠ y₀) :
    let N := I.vertices.length
    let gs := graphs I a y₀
    let z := batch (outerWidth Calibration.choice N b) a y₀ gs
    z.out = (DP.Packed.prepared a y₀ gs).out ∧
    z.work ≤ armCost N b ∧ z.out.length ≤ armCount N := by
  let σ := Calibration.choice
  have eq : graphs I a y₀ = Program.family I (Calibration.builder σ I) (Grid.size I) a y₀ := by
    have p := congrFun (congrFun (Evaluation.generate_eq I (produce σ I)) a) y₀
    rw [produce_eq] at p
    exact p
  have f := (Program.sizes I (Calibration.builder σ I) (Grid.size I) (Nat.le_refl _)
    a y₀ ne).1
  rw [← eq] at f
  have l : ∀ g ∈ graphs I a y₀, Limits (outerWidth σ I.vertices.length b)
      (outerRoom σ I.vertices.length) g := by
    rw [eq]
    exact fun _ mem => outer_limits h σ ne mem
  obtain ⟨u,v,w⟩ := batch_spec l a y₀
  exact ⟨u,Nat.le_trans v (Nat.add_le_add_right (Nat.mul_le_mul_right _ f) 1),
    Nat.le_trans w (Nat.mul_le_mul_right _ f)⟩

theorem arm_length (I : Instance V) (s t : V) (gs : List (DP.Graph V)) (k : Nat)
    (eq : (batch k s t gs).out = (DP.Packed.prepared s t gs).out) :
    ∀ p ∈ (batch k s t gs).out, p.length ≤ I.vertices.length := by
  rw [eq]
  exact fun _ m => prepared_length I s t gs m

end Orienteering.Binary
