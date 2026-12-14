import Orienteering.BandBalance

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {extra : Nat}

/-- The geometric outcome for a segment, including those not contained
in one ball. No prescribed comparison vertices are inputs to menu. -/
def Arrangement (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R : Rat) (k : Nat) (ys : List V) :=
  (Saving s I a R k (beta R) ys ∧
    ∃ x y xs, List.IsInfix (route x y xs) ys ∧
      ∃ w ∈ s.library I a R x y, reward I x y xs ≤ reward I x y w ∧
        length I x y w + (I.d a y - I.d a x) + 2000*R ≤ 2*length I x y xs) ∨
  ∃ qs ∈ choices I k, Packed I a R (Scales.outside R) k ys qs ∧
    Scales.outside R < span I qs ∧ (Strip.Hit I a R ys → R ≤ span I qs) ∧
    ∃ bs ps, Account s I a R (beta R) (8*R) (Scales.outside R) k ys qs bs ps ∧
      total (Band.cost I a) bs + span I qs/3 ≤ 2*total (Strip.along I.d) ps ∧
      (total (Band.cost I a) bs + 2000*R ≤ 2*total (Strip.along I.d) ps ∨
        ∀ us, List.IsInfix us ys → (∀ r ∈ ps, ∀ z ∈ us, z ∉ r) →
          Strip.Limited I a (Scales.outside R) us)

theorem arrange (s : Scales (extra+3) (variationFactor q) E)
    (ep : 16777216 ≤ E) (count : 536870912 ≤ extra/2+1) (size : widthFor (extra/2+1) ≤ q)
    (pos : 0 < R) (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (light : AllLight I a R q s.fineDepth vs)
    (sub : List.IsInfix ys vs) (sm : Strip.Small I a R ys)
    (deviation : ¬ Strip.Limited I a (Scales.outside R) ys) :
    Arrangement s I a R (extra/2+1) ys := by
  obtain ⟨qs,m,p,_,lt,keep⟩ := Scales.window_pairs pos deviation extra
  have cap : 2*(extra/2+1)+1 ≤ extra+3 := by omega
  rcases joint (t:=beta R) (by omega : 256 ≤ E) pos (by grind : 6*R < 8*R)
    cap (wide_enough pos size) nd lim light sub sm p.toSelection p.size with saved|⟨bs,together⟩
  · exact .inl ⟨saved,saved.single pos ep count⟩
  obtain ⟨ps,acc⟩ := together.account pos (beta_le pos) p
  exact .inr ⟨qs,m,p,lt,keep,bs,ps,acc,acc.balance pos ep p,acc.large_or_small pos ep count p⟩

end Orienteering.Discount.Carve.Band
