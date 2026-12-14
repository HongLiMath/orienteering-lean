import Orienteering.BandContactLeft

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

/-- Tests use the two computed rows, the requested reward and the
required saving. They do not use the comparison order or its length. -/
def ContactOffer (I : Instance V) (a x y : V) (R k saving : Rat) (qs : Pairs V) :=
  let M := disk I x (beta R)
  let J := focused I x M
  let ds := requests x y qs
  let B := mark x y x y ds
  let m := ticks I.vertices.length
  let f := level J B x (zoneOf M B) ds (m+1)
  ∃ l r, Consecutive (rates J B x m) l r ∧
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    ∃ u, B u ∧ ∃ vs φ c, Covers J B H vs ∧ Pivot.Links J B H vs φ c ∧
    ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      k ≤ value J d.1 ∧
      let fee := contactFee J fs H p.1 vs c d.2
      ((I.d a y - I.d a x) + saving + 2*(beta R/8) + fee ≤
        total (metric I) H + 4*l*(k-lower J d) ∨
        (lower J d < k ∧ k ≤ f r ∧
          ∃ ys ψ C, Covers J B G ys ∧ Pivot.Links J B G ys ψ C ∧
            (f r-k)*(fee - reserve I J x y qs H) ≤
              (k-lower J d)*(reserve I J x y qs G-2*C)))

theorem contact_offer (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1)
    (small : Scales.outside R < Transport.span I qs)
    (big : Strip.Hit I a R (route x y xs) → R ≤ Transport.span I qs) :
    ContactOffer I a x y R (reward I x y xs) (targetSaving I a R x y xs) qs →
    Success sc I a R x y xs := by
  rintro ⟨l,r,pair,u,pin,vs,φ,c,rep,tree,p,mp,d,md,hi,pay⟩
  rcases pay with direct|⟨lo,high,ys,ψ,C,coverY,treeY,mix⟩
  · exact contact_left sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md hi direct
  exact contact_success sc rp nd sm lim sel count small big l r pair
    ys coverY treeY u pin vs rep tree p mp d md lo hi high mix

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
