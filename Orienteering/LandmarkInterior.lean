import Orienteering.LandmarkCompare

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]

variable {us vs : List (Trip V)} {pins : List V}

open Growth.Completion (onPath)

open Prune.Path (steps steps_split)
variable {r : Settings V} {xs ys zs : List V}


theorem word_length (h : xs ∈ words ys k) : xs.length ≤ k := by
  induction k generalizing xs with
  | zero => simp [words] at h; simp [h]
  | succ k ih =>
    rw [words] at h
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.zero_le _
    obtain ⟨_,_,e⟩ := List.mem_flatMap.mp m
    obtain ⟨l,sub,rfl⟩ := List.mem_map.mp e
    exact Nat.succ_le_succ (ih sub)

theorem extend_along (I : Instance V) (sub : xs.Sublist ys) :
    Strip.along I.d xs ≤ Strip.along I.d ys := by
  induction sub with
  | slnil => exact Rat.le_refl
  | @cons as bs w sub ih =>
    apply Rat.le_trans ih
    cases bs with
    | nil => exact Rat.le_refl
    | cons a bs =>
      rw [Strip.along]
      have := I.nonneg w a
      grind
  | cons₂ w sub _ => exact Refine.along_sub I w sub

theorem interior (sub : ys.Sublist (route u v xs)) :
    ∃ zs, zs.Sublist xs ∧ ys.Sublist (route u v zs) ∧ zs.length ≤ ys.length := by
  change ys.Sublist ([u]++(xs++[v])) at sub
  obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp sub
  obtain ⟨zs,c,rfl,hz,hc⟩ := List.sublist_append_iff.mp hb
  refine ⟨zs,hz,ha.append ((List.Sublist.refl zs).append hc),?_⟩
  simp only [List.length_append]; omega

theorem heavy_order (heavy : Refine.Heavy I k t u (xs++[v])) :
    ∃ ys ∈ Refine.landmarks I k, ys.Sublist xs ∧
      (k:Rat)*t ≤ total (metric I) (requests u v ys) := by
  obtain ⟨zs,m,h,b⟩ := heavy
  obtain ⟨ys,sub,add,n⟩ := interior (u := u) (v := v) (xs := xs) h
  exact ⟨ys,word_mem _ _ _ I.complete (Nat.le_trans n (word_length m)),sub,
    by rw [req_length]; exact Rat.le_trans b (extend_along I add)⟩

end Orienteering.Discount.Landmark
