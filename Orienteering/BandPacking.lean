import Orienteering.BandDemand

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

/-- Two starting projections in the same neighbourhood cannot both be
required. The strict inequalities allow equality in the spacing test. -/
def Near (I : Instance V) (a : V) (R : Rat) (e f : V × V) : Prop :=
  I.d a e.1 < I.d a f.1 + 3*R ∧ I.d a f.1 < I.d a e.1 + 3*R

theorem insert_pair (sp : Transport.Separated I a R qs)
    (far : ∀ f ∈ qs, ¬ Near I a R e f) (nn : 0 ≤ R) :
    ∃ rs, Transport.Separated I a R rs ∧ rs.length = qs.length+1 ∧
      ∀ w, w ∈ rs ↔ w = e ∨ w ∈ qs := by
  unfold Transport.Separated at *
  induction qs with
  | nil => exact ⟨[e],by simp,rfl,by simp⟩
  | cons f qs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sp
    by_cases le : I.d a f.1 + 3*R ≤ I.d a e.1
    · refine ⟨e::f::qs,List.pairwise_cons.mpr ⟨?_,sp⟩,rfl,fun w => List.mem_cons⟩
      intro w m
      rcases List.mem_cons.mp m with rfl|m
      · exact le
      have := head w m
      grind
    obtain ⟨rs,h,n,eq⟩ := ih tail (fun _ m => far _ (.tail _ m))
    refine ⟨f::rs,List.pairwise_cons.mpr ⟨?_,h⟩,by simp [n],?_⟩
    · intro w m
      rcases (eq w).mp m with rfl|m
      · have := far f (.head _)
        unfold Near at this
        grind
      exact head w m
    intro w
    simp only [List.mem_cons,eq]
    grind

def CoversPairs (I : Instance V) (a : V) (R : Rat) (ps qs : List (V × V)) :=
  ∀ e ∈ ps, ∃ f ∈ qs, Near I a R e f

/-- Start with any required pairs, for instance one attaining the scale.
If there are fewer than k selected pairs, their neighbourhoods cover ps. -/
theorem enlarge {ps : List (V × V)} (nn : 0 ≤ R)
    (sp : Transport.Separated I a R qs) (subset : qs ⊆ ps) (len : qs.length ≤ k) :
    ∃ rs, Transport.Separated I a R rs ∧ qs ⊆ rs ∧ rs ⊆ ps ∧ rs.length ≤ k ∧
      (rs.length = k ∨ CoversPairs I a R ps rs) := by
  induction n : k - qs.length using Nat.strongRecOn generalizing qs with
  | ind n ih =>
    by_cases h : qs.length = k ∨ CoversPairs I a R ps qs
    · exact ⟨qs,sp,List.Subset.refl _,subset,len,h⟩
    have missing : ∃ e ∈ ps, ∀ f ∈ qs, ¬ Near I a R e f := by
      apply Classical.byContradiction
      intro none
      apply h
      right
      intro e m
      exact Classical.byContradiction fun bad =>
        none ⟨e,m,fun f mem close => bad ⟨f,mem,close⟩⟩
    obtain ⟨e,m,far⟩ := missing
    obtain ⟨rs,h',cnt,eq⟩ := insert_pair sp far nn
    have small : qs.length < k := Nat.lt_of_le_of_ne len (fun e => h (.inl e))
    have sub : rs ⊆ ps := by
      intro w mw
      rcases (eq w).mp mw with rfl|mw
      · exact m
      exact subset mw
    obtain ⟨ws,hw,keep,sub',size,cover⟩ := ih (k-rs.length) (by omega) h' sub (by omega) rfl
    exact ⟨ws,hw,fun {w} mw => keep ((eq w).mpr (.inr mw)),sub',size,cover⟩

end Orienteering.Discount.Carve.Band
