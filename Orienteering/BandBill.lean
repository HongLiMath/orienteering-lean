import Orienteering.BandRoutes

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)} {i j : V} {b : Row V}

def Affordable (I : Instance V) (a : V) (R : Rat) (i j : V) (xs w : List V) :=
  length I i j w + (I.d a j - I.d a i) ≤ 2*length I i j xs ∧
  (Strip.Hit I a R (route i j xs) →
    length I i j w + (I.d a j - I.d a i) + R/3 ≤ 2*length I i j xs)

theorem Account.afford (pos : 0 < R) (ep : 16777216 ≤ E) (nd : (route i j xs).Nodup)
    (lim : Strip.Limited I a R (route i j xs))
    (p : Packed I a R (Scales.outside R) k (route i j xs) qs)
    (keep : Strip.Hit I a R (route i j xs) → R ≤ span I qs)
    (h : Account s I a R (beta R) H (Scales.outside R) k (route i j xs) qs bs ps) :
    Affordable I a R i j xs (itinerary bs) := by
  have len := h.1.2.1
  have price := Rat.mul_le_mul_of_nonneg_left (expense pos ep)
    (Rat.natCast_nonneg (a:=bs.length))
  have six : Scales.outside R/6*6 = Scales.outside R := Rat.div_mul_cancel (by decide)
  have sm := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len)
    (Scales.exterior_pos pos).1
  have cap := sum_lower p.large
  have le := (h.walk pos nd lim).2
  have eq : ((bs.length:Rat)*(Scales.outside R/6))*6 = (bs.length:Rat)*Scales.outside R := by
    rw [Rat.mul_assoc,six]
  have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=qs.length)) (Scales.exterior_pos pos).1
  have scale : (bs.length:Rat)*(66*Scales.tolerance E R) =
      2*((bs.length:Rat)*(33*Scales.tolerance E R)) := by grind
  have part : R/3*3 = R := Rat.div_mul_cancel (by decide)
  exact ⟨by grind,fun hit => by have := keep hit; grind⟩

theorem Arrangement.affordable (pos : 0 < R) (ep : 16777216 ≤ E)
    (nd : (route i j xs).Nodup) (lim : Strip.Limited I a R (route i j xs))
    (arr : Arrangement s I a R k (route i j xs)) :
    ∃ w ∈ routes s I a R k, Affordable I a R i j xs w ∧
      ((∃ x y ys, List.IsInfix (route x y ys) (route i j xs) ∧
        reward I x y ys ≤ reward I i j w ∧
        length I i j w + (I.d a j - I.d a i) + 2000*R ≤ 2*length I i j xs) ∨
      ∃ qs bs ps, Account s I a R (beta R) (8*R) (Scales.outside R) k (route i j xs) qs bs ps ∧
        w = itinerary bs ∧ total (value I) ps ≤ reward I i j w) := by
  rcases arr with ⟨_,x,y,ys,seg,w,m,re,le⟩|⟨qs,_,p,_,keep,bs,ps,h,_⟩
  · obtain ⟨g,pr⟩ := extend_single I a seg le
    have part : R/3*3 = R := Rat.div_mul_cancel (by decide)
    refine ⟨_,single_route s k m,⟨?_,?_⟩,.inl ⟨x,y,ys,seg,Rat.le_trans re g,pr⟩⟩
    · grind
    intro _
    grind
  exact ⟨itinerary bs,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨bs,h.1.1,rfl⟩)),
    h.afford pos ep nd lim p keep,.inr ⟨qs,bs,ps,h,rfl,(h.walk pos nd lim).1⟩⟩

end Orienteering.Discount.Carve.Band
