import Orienteering.BandQuiet

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

theorem small_segment (sm : Strip.Small I a R vs) (sub : List.IsInfix xs vs) :
    Strip.Small I a R xs := by
  obtain ⟨ls,rs,rfl⟩ := sub
  have h := Prefix.small_left sm
  clear sm
  induction ls with
  | nil => exact h
  | cons v ls ih =>
    apply ih
    rw [List.cons_append] at h
    cases eq : ls++xs with
    | nil => trivial
    | cons u ws =>
      rw [eq] at h
      exact h.2

/-- Trim both ends up to vertices in P without separating any of the
requested pairs. The retained segment may include vertices outside P. -/
theorem trim_exact (P : V → Prop) (mem : ∀ e ∈ qs, e ∈ Grid.pairs vs)
    (want : ∀ e ∈ qs, P e.1 ∧ P e.2) (nonempty : 0 < qs.length) :
    ∃ x y xs pre post, vs = pre ++ route x y xs ++ post ∧
      (∀ z ∈ pre, ¬ P z) ∧ (∀ z ∈ post, ¬ P z) ∧ P x ∧ P y ∧
      ∀ e ∈ qs, e ∈ Grid.pairs (route x y xs) := by
  induction n : vs.length using Nat.strongRecOn generalizing vs with
  | ind n ih =>
    obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil qs (List.ne_nil_of_length_pos nonempty)
    cases vs with
    | nil => exact False.elim (List.not_mem_nil (mem e m))
    | cons x vs =>
      by_cases start : P x
      · have ne : vs ≠ [] := by
          intro emp
          have h := mem e m
          simp [emp,Grid.pairs] at h
        obtain ⟨xs,y,rfl⟩ := Prefix.snoc ne
        by_cases last : P y
        · exact ⟨x,y,xs,[],[],by simp [route],by simp,by simp,start,last,mem⟩
        rw [← List.cons_append] at mem n ⊢
        have sub : ∀ f ∈ qs, f ∈ Grid.pairs (x::xs) := by
          intro f mf
          rcases (Strip.pairs_join _ _ _).mp (mem f mf) with l|r|b
          · exact l
          · simp [Grid.pairs] at r
          exact False.elim (last ((List.mem_singleton.mp b.2) ▸ (want f mf).2))
        obtain ⟨z,w,zs,pre,post,h,lp,rp,p,r,u⟩ := ih _ (by simp at n ⊢; omega) sub rfl
        refine ⟨z,w,zs,pre,post++[y],by rw [h,List.append_assoc],lp,?_,p,r,u⟩
        intro v m
        rcases List.mem_append.mp m with m|m
        · exact rp v m
        rwa [List.mem_singleton.mp m]
      have sub : ∀ f ∈ qs, f ∈ Grid.pairs vs := by
        intro f mf
        rcases List.mem_append.mp (mem f mf) with m|m
        · obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
          exact False.elim (start (want _ mf).1)
        exact m
      obtain ⟨z,w,zs,pre,post,h,lp,rp,p,r,u⟩ := ih _ (by simp at n ⊢; omega) sub rfl
      exact ⟨z,w,zs,x::pre,post,by rw [h]; rfl,List.forall_mem_cons.mpr ⟨start,lp⟩,rp,p,r,u⟩

theorem trim_pairs (P : V → Prop) (mem : ∀ e ∈ qs, e ∈ Grid.pairs vs)
    (want : ∀ e ∈ qs, P e.1 ∧ P e.2) (nonempty : 0 < qs.length) :
    ∃ x y xs, List.IsInfix (route x y xs) vs ∧ P x ∧ P y ∧
      ∀ e ∈ qs, e ∈ Grid.pairs (route x y xs) := by
  obtain ⟨x,y,xs,ls,rs,eq,_,_,p,r,m⟩ := trim_exact P mem want nonempty
  exact ⟨x,y,xs,⟨ls,rs,eq.symm⟩,p,r,m⟩

end Orienteering.Discount.Carve.Band
