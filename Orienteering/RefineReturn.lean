import Orienteering.RefineRoute

namespace Orienteering.Refine
open Growth Prune Prune.Trim Growth.Cuts
variable {V : Type} {I : Instance V} {x y z v w : V} {xs ys vs : List V}
  {n k m : Nat} {t r s : Rat}

open Growth.Completion.Restricted.Series.Loops


def restore : Node V n → Option V
  | .inl x => some x
  | .inr _ => none

variable [DecidableEq V]

theorem via_reward (I : Instance V) (x y : V) (xs : List V) (n : Nat) :
    reward (subdivide I n) (.inl x) (.inl y) (via n x y xs) = reward I x y xs := by
  let ps := route (.inl x) (.inl y) (via n x y xs)
  have none (ls : List (V × V × Fin n)) :
      Orienteering.collect (subdivide I n) ps (ls.map Sum.inr) = 0 := by
    induction ls with
    | nil => rfl
    | cons z ls ih =>
      rw [List.map_cons,Orienteering.collect,ih]
      split <;> exact Rat.zero_add 0
  suffices ∀ vs : List V, ∀ ls : List (V × V × Fin n),
      Orienteering.collect (subdivide I n) ps (vs.map Sum.inl ++ ls.map Sum.inr) =
        Orienteering.collect I (route x y xs) vs from this I.vertices _
  intro vs ls
  induction vs with
  | nil => exact none ls
  | cons z vs ih =>
    rw [List.map_cons,List.cons_append,Orienteering.collect,Orienteering.collect,ih]
    have h : Sum.inl z ∈ ps ↔ z ∈ route x y xs := via_mem ..
    simp only [h]
    rfl

omit [DecidableEq V] in
theorem projection (I : Instance V) (n : Nat) (st : DP.Labels V) (p : Node V n → Bool)
    (new : ∀ v, p (.inl v) → v ∉ st.past k ∧ v ∈ st.past m) :
    Projection (muted (subdivide I n) p) I restore st k m := by
  have paid (z : Node V n) (h : 0 < (muted (subdivide I n) p).w z) :
      ∃ v, z = .inl v ∧ p z = true := by
    change 0 < (if p z then payout I z else 0) at h
    split at h
    · cases z with
      | inl v => exact ⟨v,rfl,by assumption⟩
      | inr => exact False.elim (Rat.lt_irrefl h)
    exact False.elim (Rat.lt_irrefl h)
  constructor
  · intro u v x y l r
    cases u <;> cases v <;> simp only [restore,Option.some.injEq,reduceCtorEq] at l r
    subst x; subst y
    rename_i a b
    change I.d a b ≤ (subdivide I n).d (.inl a) (.inl b)
    rw [original]; exact Rat.le_refl
  · intro u h
    obtain ⟨v,rfl,e⟩ := paid u h
    refine ⟨v,rfl,?_,new v e⟩
    change (if p (.inl v) then I.w v else 0) ≤ _
    rw [if_pos e]
    exact Rat.le_refl
  intro u v hu hv eq
  obtain ⟨a,rfl,_⟩ := paid u hu
  obtain ⟨b,rfl,_⟩ := paid v hv
  simpa only [restore,Option.some.injEq,Sum.inl.injEq] using eq

theorem restore_walk (I : Instance V) (n : Nat) (st : DP.Labels V) (p : Node V n → Bool)
    (new : ∀ v, p (.inl v) → v ∉ st.past k ∧ v ∈ st.past m)
    (x y : V) (o : List (Node V n)) :
    let J := muted (subdivide I n) p
    length I x y (o.filterMap restore) ≤ length J (.inl x) (.inl y) o ∧
    reward J (.inl x) (.inl y) o ≤ value I (fresh st k m (route x y (o.filterMap restore))) := by
  have pr := projection I n st p new
  refine ⟨pr.length_le rfl rfl o,?_⟩
  have val := pr.value_le (route (.inl x) (.inl y) o)
  simp only [route,List.filterMap_cons,List.filterMap_append,List.filterMap_nil,restore] at val
  exact val

theorem retained (I : Instance V) (x y : V) (o : List V) (p : Node V n → Bool)
    (h : ∀ z ∈ route (.inl x) (.inl y) (via n x y o), p z = true) :
    reward (muted (subdivide I n) p) (.inl x) (.inl y) (via n x y o) = reward I x y o ∧
    length (muted (subdivide I n) p) (.inl x) (.inl y) (via n x y o) = length I x y o :=
  ⟨(muted_reward _ _ _ _ h).trans (via_reward ..),(muted_length ..).trans (via_length ..)⟩

end Orienteering.Refine
