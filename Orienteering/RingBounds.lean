import Orienteering.RingPayment

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}

variable {k δ rad : Rat} {points : List V} {paths : List (Slice V)} {h : Slice V}
  {rings : List (Ring V)} {z : Ring V}


theorem ValidRings.claimed (ok : ValidRings I A lam t g k δ base rings) (pos : 0 ≤ lam)
    (m : b ∈ earned (run I A lam).periods (allSides rings)) :
    touches b (walk rings) ∧
    ∃ h ∈ allSides rings, Within b h.parent ∧ ¬Within h.parent b := by
  obtain ⟨mb,someUse⟩ := List.mem_filter.mp m
  obtain ⟨h,mh,u⟩ := List.any_eq_true.mp someUse
  have cert := ok.parts _ mh
  obtain ⟨sub,proper,hit⟩ := cert.2.1.below (laminar (record I A pos).1)
    cert.1.listed (List.mem_filter.mpr ⟨mb,u⟩)
  refine ⟨?_,h,mh,sub,proper⟩
  obtain ⟨z,mz,side⟩ := List.mem_flatMap.mp mh
  have touch : touches b z.arcs := by
    apply closed_touch
    rcases List.mem_cons.mp side with rfl | right
    · exact .inl hit
    exact .inr ((List.mem_singleton.mp right) ▸ hit)
  obtain ⟨e,me,l⟩ := List.any_eq_true.mp touch
  exact List.any_eq_true.mpr ⟨e,List.mem_flatMap.mpr ⟨_,mz,me⟩,l⟩

theorem ValidRings.net (ok : ValidRings I A lam t g k δ base rings) (v : V) :
    total (divergence v) (walk rings) = 0 := by
  rw [walk,total_flat]
  refine Eq.trans ?_ (Prune.sum_zero rings)
  apply congr_total
  intro z m
  have vld := ok.valid z m
  exact closed_net _ vld.left.2.1.path vld.right.2.1.path v

theorem lengths (ok : ∀ z ∈ rings, ValidRing I A lam t g k δ base z) :
    total (metric I) (walk rings) ≤ (rings.length : Rat)*(2*g + 4*t + 2*k + 2*δ) ∧
    (rings.length : Rat)*(2*g - 2*k - 2*δ) ≤
      2 * total (rewardFor (run I A lam).periods) rings - total (metric I) (walk rings) := by
  induction rings with
  | nil => simp [walk,total]; grind
  | cons z rings ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨l,r⟩ := ih rest
    have c := Close.bounds h.left.2.1 h.right.2.1 h.short
    change total (metric I) z.arcs ≤ 2*g + 4*t + 2*k + 2*δ ∧
      2*g - 2*k - 2*δ ≤ 2*rewardFor (run I A lam).periods z - total (metric I) z.arcs at c
    unfold walk at *
    rw [List.flatMap_cons,total_append,List.length_cons,Rat.natCast_add]
    simp only [total]
    grind

theorem ValidRings.saving (ok : ValidRings I A lam t g k δ base rings) (pos : 0 ≤ lam) :
    (rings.length : Rat)*(2*g - 2*k - 2*δ) ≤
      4 * total Block.weight (earned (run I A lam).periods (allSides rings)) -
      total (metric I) (walk rings) := by
  have z := ok.price pos
  have h := (lengths ok.valid).2
  grind


end Reserve

end Orienteering.Discount
