import Orienteering.LeafPromotion
import Orienteering.BandLinkedRecords
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}
open Completion Poly Discount.Carve.Band.Boundary
variable {fs : List (Frame V)} {s : State V} {H H' : Pairs V}


/-- Run the ordinary option, or omit exactly one rule and then
restore it. Only the second option needs the deletion views. -/
def omitRule (j : Nat) (I : Instance V) (ps : List (V → Bool)) (p : Option (V → Bool)) :=
  match p with
  | none => (⟨ps,1⟩ : Result _)
  | some r => selectAll (fun b => ⟨!allVertices I (fun z => b z == r z),
      spanWork I.vertices.length (2*j+4)⟩) ps

omit [DecidableEq V] in
theorem omitted (j : Nat) (I : Instance V) (ps : List (V → Bool)) (r : V → Bool) :
    (omitRule j I ps (some r)).out = exceptFor I ps r := by
  rw [omitRule,select_out]; rfl

omit [DecidableEq V] in
theorem omit_bound (hi : I.vertices.length ≤ n) (hp : ps.length ≤ n)
    (j : Nat) (p : Option (V → Bool)) :
    (omitRule j I ps p).work ≤ maskWork n j ∧ (omitRule j I ps p).out.length ≤ n := by
  cases p with
  | none => exact ⟨Nat.le_add_left ..,hp⟩
  | some r =>
    rw [omitted]
    exact ⟨select_work hp (fun _ => two_le hi j),Nat.le_trans (List.length_filter_le ..) hp⟩

def restoreRun (j : Nat) (I : Instance V) (H : Pairs V) (fs : List (Frame V))
    (s : State V) (r : Option (V → Bool)) : Result (List V × List (List V × V)) :=
  let w := complete I H fs
  let bs := blockList I fs s
  let before := masks j H fs
  let after := omitRule j I before.out r
  let p := evaluate j I w.out bs after.out I.vertices I.vertices.length
  let t := evaluate j I w.out bs before.out p.out.1 p.out.1.length
  let z := stages p.out.1 t.out.2
  ⟨(p.out.1,z.out),w.work + setupWork fs.length I.vertices.length + before.work +
    after.work + p.work + t.work + z.work⟩

theorem original_eq (j : Nat) (I : Instance V) (H : Pairs V) (fs : List (Frame V))
    (s : State V) :
    (restoreRun j I H fs s none).out.1 = Completion.keep I H fs := by
  simp only [restoreRun,evaluate_eq,omitRule,masks_eq,complete_eq]
  rfl

theorem restore_eq (j : Nat) (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (s : State V) (r : V → Bool) :
    (restoreRun j I b.H fs s (some r)).out.2 =
      Discount.Carve.Band.Boundary.stages I b fs s r := by
  simp only [restoreRun,evaluate_eq,omitted,masks_eq,complete_eq,stages_eq]
  rfl

end Orienteering.Growth.Param.Wood.Measure
