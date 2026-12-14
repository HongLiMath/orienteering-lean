import Orienteering.BandWidth

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)}

theorem Saving.single (pos : 0 < R) (ep : 16777216 ≤ E)
    (count : 536870912 ≤ k) (h : Saving s I a R k (beta R) ys) :
    ∃ x y xs, List.IsInfix (route x y xs) ys ∧
      ∃ w ∈ s.library I a R x y, reward I x y xs ≤ reward I x y w ∧
        length I x y w + (I.d a y - I.d a x) + 2000*R ≤ 2*length I x y xs := by
  obtain ⟨x,y,xs,sub,g,_,_,_,_,gain,w,m,re,le⟩ := h
  have := high_return pos count ep gain
  exact ⟨x,y,xs,sub,w,m,re,by grind⟩

theorem Account.balance (pos : 0 < R) (ep : 16777216 ≤ E)
    (p : Packed I a R (Scales.outside R) k ys qs)
    (h : Account s I a R (beta R) H (Scales.outside R) k ys qs bs ps) :
    total (Band.cost I a) bs + span I qs/3 ≤ 2*total (Strip.along I.d) ps := by
  have len := h.1.2.1
  have price := Rat.mul_le_mul_of_nonneg_left (expense pos ep)
    (Rat.natCast_nonneg (a:=bs.length))
  have six : Scales.outside R/6*6 = Scales.outside R := Rat.div_mul_cancel (by decide)
  have sm := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len)
    (Scales.exterior_pos pos).1
  have cap := sum_lower p.large
  have h₁ := h.2.2.2.2.2.2.1
  have h₂ : span I qs/2*2 = span I qs := Rat.div_mul_cancel (by decide)
  have h₃ : span I qs/3*3 = span I qs := Rat.div_mul_cancel (by decide)
  have eq : ((bs.length:Rat)*(Scales.outside R/6))*6 = (bs.length:Rat)*Scales.outside R := by
    rw [Rat.mul_assoc,six]
  grind

theorem Account.large_or_small (pos : 0 < R) (ep : 16777216 ≤ E)
    (count : 536870912 ≤ k) (p : Packed I a R (Scales.outside R) k ys qs)
    (h : Account s I a R (beta R) H (Scales.outside R) k ys qs bs ps) :
    total (Band.cost I a) bs + 2000*R ≤ 2*total (Strip.along I.d) ps ∨
      ∀ us, List.IsInfix us ys → (∀ r ∈ ps, ∀ z ∈ us, z ∉ r) →
        Strip.Limited I a (Scales.outside R) us := by
  by_cases less : span I qs < (k:Rat)*Scales.outside R
  · exact .inr fun _ sub away => h.gap less sub away
  have big := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count)
    (Scales.exterior_pos pos).1
  change 536870912*Scales.outside R ≤ _ at big
  have eq := Scales.outside_eq R
  have h₃ : span I qs/3*3 = span I qs := Rat.div_mul_cancel (by decide)
  have := h.balance pos ep p
  exact .inl (by grind)

end Orienteering.Discount.Carve.Band
