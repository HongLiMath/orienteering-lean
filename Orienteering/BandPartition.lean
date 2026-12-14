import Orienteering.BandClusters

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

variable {G : Rat} {ls rs : List (V × V)}

theorem Selection.sublist (h : Selection I a R vs qs) (sub : ls.Sublist qs) :
    Selection I a R vs ls :=
  ⟨fun _ m => h.mem _ (sub.subset m),fun _ m => h.bad _ (sub.subset m),
    List.Pairwise.sublist sub h.spaced⟩

theorem partition (nn : 0 ≤ R) (pos : 0 ≤ G) (sel : Selection I a R vs qs)
    (size : qs.length ≤ k) :
    ∃ bs : List (List (V × V)), bs.flatten = qs ∧ bs.length ≤ qs.length ∧
      bs.Pairwise (Apart I a G) ∧
      ∀ b ∈ bs, Compact I a ((k:Rat)*G) b ∧ Selection I a R vs b ∧ b.length ≤ k := by
  induction n : qs.length using Nat.strongRecOn generalizing qs with
  | ind n ih =>
    by_cases zero : qs = []
    · subst qs; exact ⟨[],by simp⟩
    have nonempty := List.length_pos_iff.mpr zero
    rcases split_or_close nn pos nonempty sel.spaced with
      ⟨u,mu,v,mv,len,box⟩|⟨ls,rs,rfl,lp,rp,gap⟩
    · refine ⟨[qs],by simp,by simp; omega,by simp,?_⟩
      intro b m
      rw [List.mem_singleton.mp m]
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) pos
      exact ⟨⟨u,mu,v,mv,by grind,box⟩,sel,size⟩
    rw [List.length_append] at n size
    obtain ⟨lb,le,lsz,lo,ll⟩ := ih _ (by omega)
      (sel.sublist (List.sublist_append_left ls rs)) (by omega) rfl
    obtain ⟨rb,re,rsz,ro,rr⟩ := ih _ (by omega)
      (sel.sublist (List.sublist_append_right ls rs)) (by omega) rfl
    refine ⟨lb++rb,by simp [le,re],by rw [List.length_append]; omega,
      List.pairwise_append.mpr ⟨lo,ro,?_⟩,?_⟩
    · intro b mb c mc e me f mf
      exact gap e (le ▸ List.mem_flatten.mpr ⟨b,mb,me⟩)
        f (re ▸ List.mem_flatten.mpr ⟨c,mc,mf⟩)
    intro b m
    exact (List.mem_append.mp m).elim (ll b) (rr b)

def margin (R H : Rat) (k : Nat) := 4*R + reach R H k
def spacing (R H : Rat) (k : Nat) := 2*margin R H k + 2*R

/-- The reward region extends past both ends of every possible
surrounding window for this group of selected pairs. -/
def zone (I : Instance V) (a : V) (r : Rat) (b : List (V × V)) (z : V) : Bool :=
  b.any (fun u => decide (I.d a u.1 - r ≤ I.d a z)) &&
  b.any (fun v => decide (I.d a z ≤ I.d a v.1 + r))

theorem zone_iff (r : Rat) :
    zone I a r qs z = true ↔
      (∃ u ∈ qs, I.d a u.1-r ≤ I.d a z) ∧ ∃ v ∈ qs, I.d a z ≤ I.d a v.1+r := by
  simp [zone]

theorem disjoint (pos : 0 < R) (gap : Apart I a (spacing R H k) ls rs)
    (l : zone I a (margin R H k) ls z = true)
    (r : zone I a (margin R H k) rs z = true) : False := by
  obtain ⟨e,me,le⟩ := ((zone_iff _).mp l).1
  obtain ⟨f,mf,ge⟩ := ((zone_iff _).mp r).2
  have := gap e me f mf
  unfold spacing at this
  grind

end Orienteering.Discount.Carve.Band
