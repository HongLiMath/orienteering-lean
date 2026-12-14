import Orienteering.AdaptiveWork

/-! The local incident prices can miss the cost of crossing between
two clusters. The obstruction applies even if the realization phase
could consider all walks in the metric. -/
namespace Orienteering.Incident
open Strip Grid Transport
variable {V : Type} (I : Instance V) [DecidableEq V]

theorem positive_single {z : V} (pos : 0 < I.w z) : 0 < value I [z] := by
  have claim (vs : List V) : 0 ≤ collect I [z] vs ∧ (z ∈ vs → 0 < collect I [z] vs) := by
    induction vs with
    | nil => exact ⟨Rat.le_refl,fun m => (List.not_mem_nil m).elim⟩
    | cons v vs ih =>
      rw [collect]
      by_cases eq : v = z
      · subst v
        rw [if_pos (.head _)]
        grind
      · rw [if_neg (fun m => eq (List.mem_singleton.mp m)),Rat.zero_add]
        have ne : z ≠ v := Ne.symm eq
        rw [List.mem_cons,or_iff_right ne]
        exact ih
  exact (claim _).2 (I.complete _)

theorem triple {R : Rat} (nn : 0 ≤ R) {x y z u v : V} (small : I.d x y = 1)
    (oneZ : I.d u z = 1) (twoZ : I.d z v = 1) (diff : v ≠ u)
    (nd : [x,y,z].Nodup) :
    ∃ q ∈ rows I x y R I.vertices, value I [x,y,z] ≤ value I q ∧ charge I x y R q ≤ 4 + unit I R := by
  have mandatory' : ∀ w ∈ I.vertices, mandatory x y w = true → w ∈ [x,y,z] := by
    intro w _ h
    rcases of_decide_eq_true h with rfl | rfl
    · exact .head _
    exact .tail _ (.head _)
  obtain ⟨q,m,eq,ge⟩ := Knapsack.cover I (ticket I x y R) _ I.once nd
    (fun _ _ => I.complete _) mandatory'
  refine ⟨q,m,ge,?_⟩
  have same : charge I x y R q = charge I x y R [x,y,z] := by unfold charge; rw [eq]
  rw [same]
  have xy : x ≠ y := by intro h; subst y; rw [I.diag] at small; contradiction
  have uz : u ≠ z := by intro h; subst u; rw [I.diag] at oneZ; contradiction
  have vz : v ≠ z := by intro h; subst v; rw [I.diag] at twoZ; contradiction
  have zx : z ≠ x := by intro h; subst z; simp at nd
  have zy : z ≠ y := by intro h; subst z; simp at nd
  have c₁ := one_le I R xy
  have c₂ := one_le I R xy.symm
  have c₃ := two_le I R uz vz diff
  rw [I.symm y x,small] at c₁
  rw [small] at c₂
  rw [oneZ,twoZ] at c₃
  have charge0 : DP.total (price I x y R) [x,y,z] ≤ 4 := by
    simp [DP.total,price,xy,zx,zy]
    grind
  have len : [x,y,z].length ≤ size I :=
    Nat.le_succ_of_le (nodup_bound _ _ nd (fun _ _ => I.complete _))
  have q0 := Prefix.quantum_nonneg I nn
  have localCost := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) q0
  rw [Prefix.quantum_eq] at localCost
  have := charge_le I x y nn [x,y,z]
  grind

theorem cheap_row {x y z u v : V} (small : I.d x y = 1)
    (oneZ : I.d u z = 1) (twoZ : I.d z v = 1) (diff : v ≠ u)
    (nd : [x,y,z].Nodup) :
    ∃ q ∈ rows I x y 10 I.vertices, value I [x,y,z] ≤ value I q ∧ charge I x y 10 q ≤ 7 := by
  obtain ⟨q,m,h,b⟩ := triple I (show (0 : Rat) ≤ 10 by decide) small oneZ twoZ diff nd
  refine ⟨q,m,h,?_⟩
  have pos := unit_pos I (show (0 : Rat) ≤ 10 by decide)
  have n : ((1 : Nat) : Rat) ≤ (size I : Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_pos _)
  have := Rat.mul_le_mul_of_nonneg_right n pos
  have := allowance I (show (0 : Rat) ≤ 10 by decide)
  grind

theorem rejected {x y z u v : V} (small : I.d x y = 1)
    (oneZ : I.d u z = 1) (twoZ : I.d z v = 1) (diff : v ≠ u)
    (nd : [x,y,z].Nodup) (pos : 0 < I.w z)
    (far : ∀ w, w ≠ x → w ≠ y → I.d x w = 10) :
    Adaptive.ready I x y 10 .start .finish = false := by
  obtain ⟨q,m,le,cost⟩ := cheap_row I small oneZ twoZ diff nd
  simp only [Adaptive.ready,loc,Prefix.entire_strip,I.complete,and_self,if_true]
  apply Bool.eq_false_iff.mpr
  intro pass
  have first := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp pass q m)).1
  obtain ⟨p,_,ok⟩ := List.any_eq_true.mp first
  obtain ⟨gain,h⟩ := of_decide_eq_true ok
  have directCost : volume I (straight x y).flow = 1 := by
    simp [volume,straight,DP.total,small,Rat.add_zero]
  rw [directCost] at h
  have short : length I x y p ≤ 7 := by grind
  have sub : route x y p ⊆ [x,y] := by
    intro w mw
    by_cases xeq : w = x
    · rw [xeq]; exact .head _
    by_cases yeq : w = y
    · rw [yeq]; exact .tail _ (.head _)
    have high := via I (route_ends x y p) mw
    rw [route_length,far w xeq yeq] at high
    have := I.nonneg w y
    grind
  have more := positive_single I pos
  have decomp : value I [x,y,z] = value I [x,y] + value I [z] :=
    value_append I (xs := [x,y]) (ys := [z]) nd
  have upper : reward I x y p ≤ value I [x,y] := value_mono I (fun _ h => sub h)
  grind

end Orienteering.Incident
