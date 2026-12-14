import Orienteering.LeafOmit
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}
open Completion Poly Discount.Carve.Band.Boundary
variable {fs : List (Frame V)} {s : State V} {H H' : Pairs V}

theorem restore_le (h : Fits I H H' fs n) (j : Nat) (s : State V) (r : Option (V → Bool)) :
    (restoreRun j I H fs s r).work ≤ promoteLimit n j := by
  have le : H.length ≤ n := Nat.le_trans (Nat.le_add_right ..) h.first
  have before := h.sizes H s
  have bound := omit_bound h.vertices before.rules j r
  have after : Sizes I (complete I H fs).out (blockList I fs s)
      (omitRule j I (rules H fs) r).out n :=
    ⟨before.vertices,before.links,before.blocks,bound.2⟩
  obtain ⟨_,size,_,cost⟩ := evaluate_spec after h.vertices j
  obtain ⟨_,_,size',cost'⟩ := evaluate_spec (h.sizes H s) size j
  have initial : setupWork fs.length I.vertices.length ≤ setupWork n n :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right h.frames _))
      (Nat.add_le_add_right h.vertices _)) _
  simp only [restoreRun,masks_eq]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (complete_le h.vertices h.frames le) initial)
    (masks_le h.frames le j)) bound.1) cost) cost') ?_
  exact Nat.le_trans (stages_le size _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ size') _)


end Orienteering.Growth.Param.Wood.Measure
