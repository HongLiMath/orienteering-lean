import Orienteering.JoinStrips

/-! Discharge the original records interface from a per-strip generator.
Every stage, line, quota, connector and error bound is constructed here. -/
namespace Orienteering.Strip
open Grid Program DP
variable {V : Type} {I : Instance V} [DecidableEq V] {P : Pool V}

theorem records (h : Serves I P) : Program.Records I (network I P) (size I) := by
  intro a b _ o nd _ R radius
  obtain ⟨_,pos⟩ := Maximum.guessed I radius
  have nn : 0 ≤ R := by grind
  have e : Ends (loc a b .start) (loc a b .finish) (route a b o) := route_ends a b o
  have sub : past I a .start ⊆ past I a .finish := List.nil_subset _
  have inside : Inside I a .start .finish (route a b o) :=
    fun z _ => ⟨List.not_mem_nil,I.complete z⟩
  obtain ⟨ls,data⟩ := assemble h pos e nd radius.bound sub inside
  let s : Stage V := ⟨0,0,ls.map Line.slot⟩
  have credit : reward I a b o ≤ hi s.slots := data.gain
  refine ⟨⟨_,valid I P a b R⟩,s,[],rfl,.step (.done credit),?_⟩
  intro v m
  obtain rfl := List.mem_singleton.mp m
  have len : (route a b o).length ≤ size I := Nat.le_succ_of_le
    (nodup_bound _ _ nd (fun _ _ => I.complete _))
  refine ⟨⟨0,ls,Rat.le_refl,by simp only [s]; grind,rfl,data.entries,?_,?_,?_⟩,
    data.target,Rat.le_refl,data.joins,?_⟩
  · rw [data.ref,reference,route_length]
    simp only [loc,I.diag,excess]; grind
  · rw [data.fees,route_fees]
  · have err := Rat.le_trans data.error (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr len) (unit_pos I nn))
    have saved := data.saved radius.hit
    have room := allowance I nn
    have half : 2*(R/2) = R := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)
    simp only [s]
    grind
  · have := data.count
    simp only [s,List.length_map]
    omega

theorem performance (metric : ∀ x y, x ≠ y → 0 < I.d x y) (h : Serves I P)
    (s t : V) (B : Rat) (hB : I.d s t ≤ B) :
    length I s t (Program.solve I (network I P) (size I) s t B) ≤ B ∧
    optimum I s t B ≤ 2 * reward I s t (Program.solve I (network I P) (size I) s t B) :=
  main_of_records I _ _ metric (Nat.le_refl _) (records h) s t B hB

end Orienteering.Strip
