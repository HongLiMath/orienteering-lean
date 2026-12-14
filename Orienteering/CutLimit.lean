import Orienteering.CutRates
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}


omit [DecidableEq V] in
theorem cover_ticks (I : Instance V) (x : V) (step : 0 < η) :
    ∃ m : Nat, ∀ z, I.d x z ≤ (m:Rat)*η := by
  let f := fun z => ((I.d x z/η).floor+1).toNat
  have lim (z : V) : I.d x z ≤ (f z:Rat)*η := by
    have n : (I.d x z/η).floor + 1 ≤ (f z:Int) := by unfold f; omega
    have high := Rat.intCast_le_intCast.mpr n
    rw [Rat.intCast_natCast] at high
    have lt := Rat.lt_floor_add_one (I.d x z/η)
    have k := Rat.mul_lt_mul_of_pos_right (show I.d x z/η < (f z:Rat) by grind) step
    rw [Rat.div_mul_cancel (Rat.ne_of_gt step)] at k
    grind
  suffices aux : ∀ xs : List V, ∃ m : Nat, ∀ z ∈ xs, f z ≤ m by
    obtain ⟨m,h⟩ := aux I.vertices
    exact ⟨m,fun z => Rat.le_trans (lim z) (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (h _ (I.complete z))) (by grind))⟩
  intro xs
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons z zs ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨f z + m,?_⟩
    intro v mv
    rcases List.mem_cons.mp mv with rfl | m
    · omega
    have := h v m
    omega

theorem fine_mesh (n : Nat) {a b : Rat} (lt : b < a) :
    ∃ η, 0 < η ∧ b + 2*Param.error n η < a := by
  let c := ((3*n:Nat):Rat)*(n:Rat)
  have cn : 0 ≤ c := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  let η := (a-b)/(2*c+1)
  have eq : η*(2*c+1) = a-b := Rat.div_mul_cancel (by grind)
  have pos : 0 < η := by
    apply Rat.not_le.mp
    intro no
    have h := Rat.mul_le_mul_of_nonneg_right no (show 0 ≤ 2*c+1 by grind)
    grind
  refine ⟨η,pos,?_⟩
  have e : Param.error n η = c*η := by unfold Param.error c; grind
  rw [e]; grind

theorem compare_prices (fixed : A x = true) (pos : 0 ≤ lam)
    (wgt : Weights g) (p : V → Bool)
    (h : ∀ t, 0 ≤ t → rate (sample I A lam t) g ≤ rate (sample (muted I p) A lam t) g) :
    prices (run I A lam).periods g ≤ prices (run (muted I p) A lam).periods g := by
  apply Rat.not_lt.mp
  intro lt
  obtain ⟨η,step,small⟩ := fine_mesh I.vertices.length lt
  have nn : 0 ≤ η := by grind
  obtain ⟨m,cover⟩ := cover_ticks I x step
  have old := (sampled_prices fixed wgt pos nn cover).1
  have new := (sampled_prices (I := muted I p) fixed wgt pos nn cover).2
  have le : approximation I A lam η m g ≤ approximation (muted I p) A lam η m g := by
    apply sum_le
    intro k _
    exact Rat.mul_le_mul_of_nonneg_right (h _ (Rat.mul_nonneg Rat.natCast_nonneg nn)) nn
  rw [show (muted I p).vertices = I.vertices from rfl] at new
  grind

theorem survives (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (wgt : Weights g) (away : Away p g) :
    prices (run I A lam).periods g ≤ prices (run (muted I p) A lam).periods g := by
  apply compare_prices fixed pos wgt
  intro t nn
  obtain ⟨_,_,big⟩ := sample_course I fixed pos nn
  obtain ⟨_,_,low⟩ := sample_course (muted I p) fixed pos nn
  apply compare_rates big.sound (course_of_muted low).sound wgt
  intro v hv
  obtain ⟨a,_,h⟩ := untouched I p fixed pos nn v (away _ hv)
  exact ⟨a,h⟩

end Orienteering.Growth.Cuts
