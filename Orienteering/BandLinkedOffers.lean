import Orienteering.BandLinkedNormal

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
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}


noncomputable def adjustedLink (I J : Instance V) (a x y z : V)
    (B M : V → Bool) (ds : Pairs V) (m : Nat) (R saving l c : Rat)
    (vs : List V) (p : Pairs V × Pairs V) (d : List V × V) : Offer :=
  let H := rowArcs J x B M ds m l
  let fs := (Growth.run J B l).periods
  let add := charge J fs vs p.1 - charge J fs vs H
  ⟨value J d.1,lower J d,2*c+2*(beta R/8)+add+2*prices fs (across z d.2)+
    (I.d a y-I.d a x)+saving-total (metric I) H⟩

/-- Every offer is read from a single computed table. An offer has
both a reward ceiling and a price, which cannot be selected separately. -/
def Linked (I J : Instance V) (a x y : V) (B M : V → Bool) (ds : Pairs V)
    (m : Nat) (R saving l r : Rat) (b : Offer) :=
  (∃ vs φ c, let G := rowArcs J x B M ds m r
    Covers J B G vs ∧ Pivot.Links J B G vs φ c ∧ b = ordinaryLink I J a x y B M ds m R saving r c) ∨
  ∃ u, B u ∧ ∃ vs φ c, let H := rowArcs J x B M ds m l
    Covers J B H vs ∧ Pivot.Links J B H vs φ c ∧
    ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      ∃ z, B z ∧ b = adjustedLink I J a x y z B M ds m R saving l c vs p d

theorem of_linked (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    ∀ b, Linked I J a x y B M ds m R (targetSaving I a R x y xs) l r b →
      b.pays l (reward I x y xs) → Success sc I a R x y xs := by
  intro M J ds B m l r pair b off pays
  rcases off with ⟨vs,φ,c,rep,tree,rfl⟩|⟨u,pin,vs,φ,c,rep,tree,p,mp,d,md,z,hz,rfl⟩
  · exact base_success sc rp nd sm lim sel count l r (ends pair).2 (.inr pair) vs rep tree pays
  obtain ⟨w,mw,re,len⟩ := linked_route sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md
  specialize len z hz
  refine ⟨w,mw,afford rp ?_,Rat.le_trans pays.1 re⟩
  have fee := pays.2
  simp only [adjustedLink] at fee
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
