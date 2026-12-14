import Orienteering.BandSurround

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

variable {G : Rat} {ls rs : List (V × V)}

def Apart (I : Instance V) (a : V) (G : Rat) (ls rs : List (V × V)) :=
  ∀ e ∈ ls, ∀ f ∈ rs, I.d a f.1 + G ≤ I.d a e.1

def Compact (I : Instance V) (a : V) (W : Rat) (qs : List (V × V)) :=
  ∃ u ∈ qs, ∃ v ∈ qs, I.d a v.1 ≤ I.d a u.1 + W ∧
    ∀ z ∈ qs, I.d a u.1 ≤ I.d a z.1 ∧ I.d a z.1 ≤ I.d a v.1

/-- A sequence of ordered starts either has a wide gap or is no wider
than the sum of the bounds on consecutive gaps. -/
theorem split_or_close (nn : 0 ≤ R) (pos : 0 ≤ G) (ne : 0 < qs.length)
    (ord : Transport.Separated I a R qs) :
    Compact I a ((qs.length:Rat)*G) qs ∨
    ∃ ls rs, qs = ls ++ rs ∧ 0 < ls.length ∧ 0 < rs.length ∧ Apart I a G ls rs := by
  unfold Transport.Separated at ord
  induction qs with
  | nil => simp at ne
  | cons e qs ih =>
    obtain ⟨up,rest⟩ := List.pairwise_cons.mp ord
    by_cases empty : qs = []
    · subst qs
      refine .inl ⟨e,.head _,e,.head _,?_,?_⟩
      · simp only [List.length_cons,List.length_nil,Rat.natCast_add,Rat.add_mul]
        grind
      intro z m
      rw [List.mem_singleton.mp m]
      exact ⟨Rat.le_refl,Rat.le_refl⟩
    rcases ih (List.length_pos_iff.mpr empty) rest with
      ⟨u,mu,v,mv,small,inside⟩|⟨ls,rs,rfl,lp,rp,gap⟩
    · by_cases far : I.d a v.1+G ≤ I.d a e.1
      · refine .inr ⟨[e],qs,rfl,by simp,List.length_pos_iff.mpr empty,?_⟩
        intro b mb c mc
        rw [List.mem_singleton.mp mb]
        have := (inside c mc).2
        grind
      refine .inl ⟨u,.tail _ mu,e,.head _,?_,?_⟩
      · rw [List.length_cons,Rat.natCast_add,Rat.add_mul]
        grind
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · have := up u mu
        grind
      have := (inside z m).1
      have := up z m
      grind
    refine .inr ⟨e::ls,rs,rfl,Nat.succ_pos _,rp,?_⟩
    intro b mb c mc
    rcases List.mem_cons.mp mb with rfl|mb
    · obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil ls (List.ne_nil_of_length_pos lp)
      have := gap z mz c mc
      have := up z (List.mem_append.mpr (.inl mz))
      grind
    exact gap b mb c mc

end Orienteering.Discount.Carve.Band
