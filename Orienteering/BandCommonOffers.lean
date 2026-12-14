import Orienteering.BandCommonReserve

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}

/-- A comparison-independent description of the covered quotas for a
fixed request list. The last clause checks one insertion and one view. -/
def Supports (I : Instance V) (x y : V) (R k : Rat) (qs : Pairs V) : Prop :=
  let M := disk I x (beta R)
  let J := focused I x M
  let ds := requests x y qs
  let B := mark x y x y ds
  let m := ticks I.vertices.length
  let f := level J B x (zoneOf M B) ds (m+1)
  (∃ l r, r ∈ rates J B x m ∧ (l = r ∨ Consecutive (rates J B x m) l r) ∧
    k ≤ f r ∧
    let G := rowArcs J x B M ds m r
    ∃ ys ψ C, Covers J B G ys ∧ Pivot.Links J B G ys ψ C ∧
      2*C + 4*l*(f r-k) ≤ reserve I J x y qs G) ∨
  ∃ l r, Consecutive (rates J B x m) l r ∧
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    let old := Growth.Completion.keep J H fs
    ∃ u, B u ∧ ∃ vs φ c, Covers J B H vs ∧ Pivot.Links J B H vs φ c ∧
    ((f l < k ∧ ∃ front back, order J x y B H G r = front ++ back ∧
      (∃ p ∈ loop H u front, k ≤ value J (promoted J p.1 p.2 fs)) ∧
      ∀ v ∈ front, ∃ z, B z ∧
        2*c+Rebate.prefixPeak J old l u front+4*prices fs (across z v) ≤ reserve I J x y qs H) ∨
    (k ≤ f r ∧ ∃ ys ψ C, Covers J B G ys ∧ Pivot.Links J B G ys ψ C ∧
      ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      lower J d < k ∧ k ≤ value J d.1 ∧
      ∃ z, B z ∧ (f r-k)*(insertion J fs H p.1 vs c z d.2 - reserve I J x y qs H) ≤
        (k-lower J d)*(reserve I J x y qs G-2*C)))

private theorem enough {a b c d e f g : Rat} (h : a + 6*b + c + d ≤ e)
    (q : f+g ≤ d) : f+6*b+c+a-e+g ≤ 0 := by grind

private theorem prepaid {a b c d e f : Rat} (h : a + 6*b + c + d ≤ e)
    (nn : 0 ≤ b) (u : f ≤ d) : f+c+a+2*b ≤ e := by grind

theorem supported (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1)
    (small : Scales.outside R < Transport.span I qs)
    (big : Strip.Hit I a R (route x y xs) → R ≤ Transport.span I qs) :
    Supports I x y R (reward I x y xs) qs → Success sc I a R x y xs := by
  intro offer
  let M := disk I x (beta R)
  let J := focused I x M
  let B := mark x y x y (requests x y qs)
  have len (t) (m : t ∈ rates J B x (ticks I.vertices.length)) :=
    (room rp nd sm lim sel small big t (nonneg_rates J B x m)).2
  rcases offer with ⟨l,r,m,pair,high,ys,ψ,C,rep,tree,pay⟩ |
    ⟨l,r,pair,u,pin,vs,φ,c,rep,tree,rest⟩
  · apply base_success sc rp nd sm lim sel count l r m pair ys rep tree
    exact ⟨high,enough (len r m) pay⟩
  rcases rest with ⟨lo,front,back,eq,reach,fees⟩ |
    ⟨high,ys,ψ,C,coverY,treeY,p,mp,d,md,lo,hi,z,fixed,pay⟩
  · apply localized sc rp nd sm lim sel count l r pair u pin front back eq lo reach vs rep tree
    intro v mem
    obtain ⟨z,mark,bill⟩ := fees v mem
    have eq : beta R/8*8 = beta R := Rat.div_mul_cancel (by decide)
    have nn := (beta_small rp).1
    exact ⟨z,mark,prepaid (len l (ends pair).1) (by grind) bill⟩
  exact reserve_success sc rp nd sm lim sel count small big l r pair
    ys coverY treeY u pin vs rep tree p mp d md z fixed lo hi high pay

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
