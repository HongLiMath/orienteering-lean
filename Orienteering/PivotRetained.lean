import Orienteering.BandPackedTotal


namespace Orienteering.Prune
open DP
open Classical
noncomputable section
variable {V : Type} {T : Hierarchy V} {E G : Graph V}
    {M F S X : Region V} {v z : V}


variable {I : Instance V} {rows : V → List (Atom V)} {lam err : Rat} {K : Region V}

/-- A vertex omitted at a deletion is also absent from the final pruned
tree. Intersect its two covering rules by taking the smaller one. -/
theorem retained_row (p : Point T E G M F S v) (alloc : Allocation I T X rows lam err)
    (prior : ∀ w, M w ∨ Covered T M w ∨ (rows w = [] ∧ ¬ X w))
    (old : ∀ w, ¬ K w → Covered T K w) (kept : Sub K (rest F (one v))) (z : V) :
    total (paid F) (rows z) - total (paid X) (rows z) ≤
    total (chainPay (rest S K) v) (rows z) +
      (lam * ((if rest F (one v) z then I.w z else 0) - (if X z then I.w z else 0)) + err) := by
  apply row_comparison alloc prior (K := rest F (one v)) (fun _ h => h.1)
    (chainPay (rest S K) v) (lower_chain (rest S K) v) _ z
  intro w mw gone
  obtain ⟨D,r,dw,chain⟩ := cover_payment p mw gone
  obtain ⟨B,rule,bw,away⟩ := old w (fun h => gone (kept h))
  have cut : ∃ R, T.rule R ∧ R w ∧ Sub R D ∧ Sub R B := by
    rcases T.nested (T.member r) (T.member rule) with inc|inc|dis
    · exact ⟨D,r,dw,fun _ h => h,inc⟩
    · exact ⟨B,rule,bw,inc,fun _ h => h⟩
    exact (dis dw bw).elim
  obtain ⟨R,rr,rw,rd,rb⟩ := cut
  refine ⟨R,rr,rw,?_⟩
  intro d hd sub
  unfold paid
  split
  · rename_i hit
    have owner := alloc.owner w d hd
    obtain ⟨inc,vx⟩ := chain d.cell owner.1 owner.2 (sub.trans rd) hit
    have only : Sub d.cell (rest S K) := fun _ h => ⟨inc h,away (rb (sub h))⟩
    rw [chainPay,if_pos (And.intro only vx)]
    exact Rat.le_refl
  · exact lower_chain (rest S K) v d

theorem retained_payment (p : Point T E G M F S v) (alloc : Allocation I T X rows lam err)
    (prior : ∀ w, M w ∨ Covered T M w ∨ (rows w = [] ∧ ¬ X w))
    (old : ∀ w, ¬ K w → Covered T K w) (kept : Sub K (rest F (one v))) :
    priceOn I rows F - priceOn I rows X ≤
      lam * (rewardSet I (rest F (one v)) - rewardSet I X) +
        chainPrice I rows (rest S K) v + (I.vertices.length : Rat) * err := by
  unfold priceOn rewardSet chainPrice
  generalize I.vertices = vs
  induction vs with
  | nil =>
    simp only [total,List.length_nil]
    grind
  | cons z vs ih =>
    have hz := retained_row p alloc prior old kept z
    simp only [total,List.length_cons,Rat.natCast_add]
    have eq (a b c d : Rat) :
        lam * ((a+b) - (c+d)) = lam * (a-c) + lam * (b-d) := by grind
    rw [eq,Rat.add_mul]
    grind

end
end Orienteering.Prune
