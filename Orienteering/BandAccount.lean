import Orienteering.BandSum

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)} {δ : Rat}

/-- All bounds refer to the same list of rows and to the same disjoint
subpaths of the comparison. The cost still excludes the gaps. -/
def Account (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R t H δ : Rat) (k : Nat) (ys : List V) (qs : List (V × V))
    (bs : List (Row V)) (ps : List (List V)) :=
  Together s I a R t H k ys qs bs ∧ ps.length = bs.length ∧
  (∀ p ∈ ps, List.IsInfix p ys) ∧ ps.Pairwise (Later I a R) ∧
  total (value I) ps ≤ total (earnings I a R H k) bs ∧
  total (earnings I a R H k) bs ≤ value I (bs.flatMap visits) ∧
  total (Band.cost I a) bs + span I qs/2 ≤
    2*total (Strip.along I.d) ps + (bs.length:Rat)*(33*Scales.tolerance E R) ∧
  ((k:Rat)*δ ≤ span I qs ∨
    ∀ f ∈ significant I a δ ys, ∃ p ∈ ps, f ∈ Grid.pairs p)

theorem Together.account (pos : 0 < R) (low : t ≤ δ) (p : Packed I a R δ k ys qs)
    (h : Together s I a R t H k ys qs bs) :
    ∃ ps, Account s I a R t H δ k ys qs bs ps := by
  obtain ⟨ps,len,sub,order,_,cover,re,pr⟩ := sum_rows pos h.2.2.2.1 h.2.2.2.2
  rw [h.2.2.1] at pr
  refine ⟨ps,h,len,sub,order,re,joint_reward pos h.2.2.2.1,pr,?_⟩
  rcases p.cover with eq|all
  · exact .inl (p.enough eq)
  right
  intro f m
  obtain ⟨e,me,near⟩ := all f m
  obtain ⟨b,mb,eb,_⟩ := h.protected_pairs e me
  obtain ⟨xs,mem,inside⟩ := cover b mb
  obtain ⟨history,bad,big⟩ := significant_iff.mp m
  exact ⟨_,mem,inside f (significant_iff.mpr ⟨history,bad,by grind⟩)
    e eb near⟩

theorem Account.gap (h : Account s I a R t H δ k ys qs bs ps)
    (small : span I qs < (k:Rat)*δ) (sub : List.IsInfix xs ys)
    (out : ∀ p ∈ ps, ∀ v ∈ xs, v ∉ p) : Strip.Limited I a δ xs := by
  intro e m bad
  apply Rat.not_lt.mp
  intro big
  have hit := h.2.2.2.2.2.2.2.resolve_left (Rat.not_le.mpr small)
  have all : e ∈ Grid.pairs ys := by
    obtain ⟨l,r,rfl⟩ := sub
    exact (Strip.pairs_join ..).mpr (.inl ((Strip.pairs_join ..).mpr (.inr (.inl m))))
  obtain ⟨p,mp,has⟩ := hit e (significant_iff.mpr ⟨all,bad,big⟩)
  exact out p mp _ (ends_mem m).1 (ends_mem has).1

end Orienteering.Discount.Carve.Band
