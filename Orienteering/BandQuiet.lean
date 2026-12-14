import Orienteering.BandRounds

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

variable {B J : Rat}

def Quiet (I : Instance V) (a : V) (t H c : Rat) (vs : List V) :=
  ∀ e ∈ significant I a t vs, I.d a e.1 ≤ c-H ∨ c+H ≤ I.d a e.1

def reach (R H : Rat) (k : Nat) := (k:Rat)*(2*H+3*R)

theorem step_reach (k : Nat) (R H : Rat) :
    reach R H (k+1) = reach R H k + 2*H+3*R := by
  unfold reach
  rw [Rat.natCast_add,Rat.add_mul]
  grind

/-- Look for a boundary in an interval of a prescribed length. If none
exists then k separated requests fit in the same interval, up to H
on its left. -/
theorem quiet_or_many (pos : 0 < R) (nn : 0 ≤ H) (B : Rat) (k : Nat) :
    (∃ c, B ≤ c ∧ c ≤ B + reach R H k ∧ Quiet I a t H c vs) ∨
    ∃ qs, Selection I a R vs qs ∧ qs.length = k ∧
      (∀ e ∈ qs, t < I.d e.1 e.2) ∧
      ∀ e ∈ qs, B-H ≤ I.d a e.1 ∧ I.d a e.1 ≤ B + reach R H k - H - 3*R := by
  induction k with
  | zero =>
    exact .inr ⟨[],⟨by simp,by simp,by simp [Transport.Separated]⟩,rfl,by simp,by simp⟩
  | succ k ih =>
    rw [step_reach]
    rcases ih with ⟨c,l,h,s⟩ | ⟨qs,sel,size,big,inside⟩
    · exact .inl ⟨c,l,by grind,s⟩
    have nonneg : 0 ≤ reach R H k :=
      Rat.mul_nonneg Rat.natCast_nonneg (by grind)
    let c := B + reach R H k
    by_cases q : Quiet I a t H c vs
    · exact .inl ⟨c,by unfold c; grind,by unfold c; grind,q⟩
    have hit : ∃ e ∈ significant I a t vs, c-H < I.d a e.1 ∧ I.d a e.1 < c+H := by
      apply Classical.byContradiction
      intro missing
      apply q
      intro e m
      by_cases l : I.d a e.1 ≤ c-H
      · exact .inl l
      exact .inr (Rat.not_lt.mp fun r => missing ⟨e,m,Rat.not_le.mp l,r⟩)
    obtain ⟨e,m,left,right⟩ := hit
    obtain ⟨mem,bad,large⟩ := significant_iff.mp m
    unfold c at left right
    refine .inr ⟨e::qs,⟨List.forall_mem_cons.mpr ⟨mem,sel.mem⟩,
      List.forall_mem_cons.mpr ⟨bad,sel.bad⟩,List.pairwise_cons.mpr ⟨?_,sel.spaced⟩⟩,
      by simp [size],List.forall_mem_cons.mpr ⟨large,big⟩,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · intro f mf
      have := (inside f mf).2
      grind
    · grind
    intro f mf
    have := inside f mf
    grind

end Orienteering.Discount.Carve.Band
