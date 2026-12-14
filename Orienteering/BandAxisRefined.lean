import Orienteering.BandAxisOverlap

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n} {z₀ : Node V n} {ds : List (Node V n)}


def source (n : Nat) : Node V n → V
  | .inl x => x
  | .inr e => e.1

omit [DecidableEq V] in
theorem runs (x y : V) (n k : Nat) (le : k ≤ n) :
    (trail x y n k).Nodup ∧
      ∀ v ∈ trail x y n k, ∃ i : Fin n, v = .inr (x,y,i) ∧ i.val < k := by
  induction k with
  | zero => simp [trail]
  | succ k ih =>
    obtain ⟨nd,atX⟩ := ih (by omega)
    rw [trail_next,site,dif_pos (show k < n from le)]
    refine ⟨List.nodup_append.mpr ⟨nd,by simp,?_⟩,?_⟩
    · intro u m v hv eq
      obtain ⟨i,rfl,lt⟩ := atX _ m
      simp only [List.mem_singleton] at hv
      rw [hv] at eq
      have e : i.val = k := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj eq)).2).2
      omega
    intro v m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨i,eq,lt⟩ := atX _ m
      exact ⟨i,eq,by omega⟩
    exact ⟨⟨k,le⟩,List.mem_singleton.mp m,Nat.lt_succ_self k⟩

omit [DecidableEq V] in
theorem refined_once (n : Nat) (nd : vs.Nodup) :
    (refined n vs).Nodup ∧ ∀ v ∈ refined n vs, source n v ∈ vs := by
  induction vs with
  | nil => simp [refined]
  | cons x xs ih =>
    cases xs with
    | nil => simp [refined,Refine.expand,source]
    | cons y ys =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      obtain ⟨tail,fromTail⟩ := ih rest
      obtain ⟨fine,fromX⟩ := runs x y n n (Nat.le_refl _)
      rw [refined_pair]
      refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨fine,tail,?_⟩⟩,?_⟩
      · intro m
        rcases List.mem_append.mp m with m|m
        · obtain ⟨i,e,_⟩ := fromX _ m
          contradiction
        exact fresh (fromTail _ m)
      · intro u m v hv eq
        obtain ⟨i,rfl,_⟩ := fromX _ m
        rw [← eq] at hv
        exact fresh (fromTail _ hv)
      intro v m
      rcases List.mem_cons.mp m with rfl|m
      · exact .head _
      rcases List.mem_append.mp m with m|m
      · obtain ⟨i,rfl,_⟩ := fromX _ m
        exact .head _
      exact .tail _ (fromTail _ m)

omit [DecidableEq V] in
theorem refined_infix (n : Nat) (h : List.IsInfix (x::xs) vs) :
    List.IsInfix (refined n (x::xs)) (refined n vs) := by
  obtain ⟨l,r,rfl⟩ := h
  rw [List.append_assoc]
  have pref (xs : List V) (x : V) : ∃ t, refined n (x::xs) ++ t = refined n ((x::xs) ++ r) := by
    induction xs generalizing x with
    | nil => exact ⟨Refine.expand n x r,rfl⟩
    | cons y ys ih =>
      obtain ⟨t,eq⟩ := ih y
      refine ⟨t,?_⟩
      simp only [List.cons_append,refined_pair,List.append_assoc] at eq ⊢
      rw [eq]
  induction l with
  | nil =>
    obtain ⟨t,eq⟩ := pref xs x
    exact ⟨[],t,eq⟩
  | cons z l ih =>
    apply ih.trans
    simp only [List.cons_append]
    cases l ++ (x::(xs ++ r)) with
    | nil => simp [refined]
    | cons u us =>
      rw [refined_pair]
      exact ⟨.inl z :: trail z u n n,[],by simp⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
