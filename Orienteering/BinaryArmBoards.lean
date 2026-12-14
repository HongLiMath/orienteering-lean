import Orienteering.BinaryGenerate

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {a₀ b₁ : V} {w : Nat} {inputs : List Fraction}


def arm (T : Tables V) (N k : Nat) (a b : V) (nets : List (Program.Network V)) :=
  let gs := generateBoards T N k a b nets
  let u := solveAll (registerWidth N k) a b gs.out
  (⟨u.out,gs.work+u.work+6⟩ : Eval _)

def armWork (N k : Nat) :=
  makeCost N k + batchCost (registerWidth N k) (outerRoom Calibration.choice N)
    (Program.graphCount N) + 6

theorem graph_count (I : Instance V) (ne : a₀ ≠ b₁) :
    (graphs I a₀ b₁).length ≤ Program.graphCount I.vertices.length := by
  have e := congrFun (congrFun (Evaluation.generate_eq I (produce Calibration.choice I)) a₀) b₁
  rw [graphs,e]
  exact (Program.sizes I _ _ (Nat.le_refl _) a₀ b₁ ne).1

theorem Data.arm_spec (h : Data k T I B) (ne : a₀ ≠ b₁) :
    let N := I.vertices.length
    let z := arm T N k a₀ b₁ (networks I a₀ b₁)
    z.out = (DP.Packed.prepared a₀ b₁ (graphs I a₀ b₁)).out ∧
    z.work ≤ armWork N k ∧ z.out.length ≤ armCount N := by
  obtain ⟨e,d⟩ := h.generate ne
  obtain ⟨u,p,q⟩ := solveAll_spec e (graphs_limits h.raw ne) a₀ b₁
  have f := graph_count I ne
  have w := Nat.le_trans p (Nat.add_le_add_right (Nat.mul_le_mul_right _ f) 1)
  exact ⟨u,Nat.add_le_add_right (Nat.add_le_add d w) _,
    Nat.le_trans q (Nat.mul_le_mul_right _ f)⟩

end Orienteering.Binary
