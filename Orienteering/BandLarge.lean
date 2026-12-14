import Orienteering.BandPrefix

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

/-- Used to analyse coverage. No list of comparison pairs enters the
definition of choices or demands. -/
def significant (I : Instance V) (a : V) (t : Rat) (vs : List V) :=
  (Grid.pairs vs).filter fun z =>
    decide (2*(I.d a z.2-I.d a z.1) < I.d z.1 z.2 ∧ t < I.d z.1 z.2)

theorem significant_iff :
    e ∈ significant I a t vs ↔ e ∈ Grid.pairs vs ∧ Grid.bad I a e ∧ t < I.d e.1 e.2 := by
  simp [significant,Grid.bad]

structure Packed (I : Instance V) (a : V) (R t : Rat) (k : Nat) (vs : List V)
    (qs : List (V × V)) : Prop extends Selection I a R vs qs where
  size : qs.length ≤ k
  large : ∀ e ∈ qs, t < I.d e.1 e.2
  cover : qs.length = k ∨ CoversPairs I a R (significant I a t vs) qs

theorem choose {ps : List (V × V)} (nn : 0 ≤ R)
    (seed : ps ⊆ significant I a t vs) (small : ps.length ≤ k)
    (sp : Transport.Separated I a R ps) :
    ∃ qs, Packed I a R t k vs qs ∧ ps ⊆ qs := by
  obtain ⟨qs,h,keep,mem,len,cov⟩ := enlarge nn sp seed small
  exact ⟨qs,⟨⟨fun _ m => (significant_iff.mp (mem m)).1,
    fun _ m => (significant_iff.mp (mem m)).2.1,h⟩,len,
    fun _ m => (significant_iff.mp (mem m)).2.2,cov⟩,keep⟩

theorem choose_max (nn : 0 ≤ R) (low : t < R) (room : 0 < k) (hit : Strip.Hit I a R vs) :
    ∃ qs, Packed I a R t k vs qs ∧ ∃ e ∈ qs, I.d e.1 e.2 = R := by
  obtain ⟨e,m,b,h⟩ := hit
  have inc : [e] ⊆ significant I a t vs := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact significant_iff.mpr ⟨m,b,by rwa [h]⟩
  obtain ⟨qs,hq,keep⟩ := choose nn inc room (by simp [Transport.Separated])
  exact ⟨qs,hq,e,keep (.head _),h⟩

theorem Packed.empty_region {ws : List V} (p : Packed I a R t k vs qs)
    (short : qs.length ≠ k) (sub : List.IsInfix ws vs)
    (away : ∀ u ∈ ws, ∀ e ∈ qs, I.d a u + 3*R ≤ I.d a e.1 ∨ I.d a e.1 + 3*R ≤ I.d a u) :
    Strip.Limited I a t ws := by
  intro e m b
  apply Rat.not_lt.mp
  intro ht
  have all : e ∈ Grid.pairs vs := by
    obtain ⟨l,r,eq⟩ := sub
    rw [← eq]
    exact (Strip.pairs_join ..).mpr (.inl ((Strip.pairs_join ..).mpr (.inr (.inl m))))
  obtain ⟨f,mf,h⟩ := p.cover.resolve_left short e (significant_iff.mpr ⟨all,b,ht⟩)
  have := away e.1 (ends_mem m).1 f mf
  unfold Near at h
  grind

end Orienteering.Discount.Carve.Band
