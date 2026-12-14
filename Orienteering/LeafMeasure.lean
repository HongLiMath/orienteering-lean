import Orienteering.LeafLists
import Orienteering.BandMeter
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}

/-- The mass is counted with multiplicity. No hypothesis about a
hierarchy, the forest or the validity of a trial is needed. -/
def mass (xs : List V) (p : V → Bool) := (xs.filter p).length

omit [DecidableEq V] in
theorem mass_le (xs : List V) (p : V → Bool) : mass xs p ≤ xs.length :=
  List.length_filter_le ..

omit [DecidableEq V] in
theorem distribute (inc : included I r p) (xs : List V) :
    mass xs p = mass xs r + mass (dropSet xs r) p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have le : r x → p x := fun h => included_iff.mp inc h
    unfold mass dropSet at ih ⊢
    cases hr : r x <;> cases hp : p x <;> simp [hr,hp] at ih ⊢ <;> grind

theorem parts (sel : pick I f bs ps xs p = some r) :
    mass xs p = mass xs r + mass (dropSet xs r) p ∧
    0 < mass xs r ∧ 0 < mass (dropSet xs r) p := by
  have ok := List.find?_some sel
  simp only [testPart,Bool.and_eq_true] at ok
  obtain ⟨inc,eligibleR,properR,_⟩ := ok
  obtain ⟨e,mem,_⟩ := alone_iff.mp eligibleR
  obtain ⟨_,a⟩ := List.mem_filter.mp mem
  obtain ⟨inX,_,atR,_⟩ := of_decide_eq_true a
  obtain ⟨z,mz,atP,out⟩ := proper_iff.mp properR
  refine ⟨distribute inc _,List.length_pos_of_mem (List.mem_filter.mpr ⟨inX,atR⟩),?_⟩
  exact List.length_pos_of_mem (List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨mz,by simp [accepts] at out; simp [out]⟩,atP⟩)

theorem work_mass (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p : V → Bool) (n : Nat) :
    (calls I f bs ps xs p n + 1 ≤ 2*mass xs p ∨
      calls I f bs ps xs p n = 1 ∧ mass xs p = 0) ∧
    (peelRun I f bs ps xs p n).length ≤ mass xs p := by
  induction n generalizing xs p with
  | zero =>
    rw [calls,peelRun,List.length_nil]
    omega
  | succ n ih =>
    rw [calls,peelRun]
    cases sel : pick I f bs ps xs p with
    | none =>
      change (1+1 ≤ 2*mass xs p ∨ 1 = (1:Nat) ∧ mass xs p = 0) ∧ (xs.find? p).toList.length ≤ mass xs p
      cases here : xs.find? p with
      | none =>
        refine ⟨?_,Nat.zero_le _⟩
        by_cases hz : mass xs p = 0
        · exact .inr ⟨rfl,hz⟩
        exact .inl (Nat.mul_le_mul_left 2 (Nat.pos_of_ne_zero hz))
      | some v =>
        have nonempty : 0 < mass xs p := List.length_pos_of_mem
          (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some here,List.find?_some here⟩)
        simp only [Option.toList_some,List.length_cons,List.length_nil]
        omega
    | some r =>
      obtain ⟨eq,left,right⟩ := parts sel
      have a := ih xs r
      have b := ih (dropSet xs r) p
      simp only [List.length_append]
      omega

end Orienteering.Growth.Param.Wood.Measure
