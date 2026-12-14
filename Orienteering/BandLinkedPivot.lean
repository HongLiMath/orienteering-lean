import Orienteering.BandLinkedRoute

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
variable {φ : Prune.Region V → Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}

/-- The same walk covers the quota and the bound with the component
links, the exact charge of the prefix and the single deletion. -/
theorem linked_pivot (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    f l < reward I x y xs → reward I x y xs ≤ f r →
    let H := rowArcs J x B M ds m l
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →

    ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      lower J d < reward I x y xs ∧ reward I x y xs ≤ value J d.1 ∧
      ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
      ∀ z, B z → length I x y w + total (metric I) H ≤ 2*length I x y xs +
        4*l*(lower J d - reward I x y xs)+2*c+2*(beta R/8)+
        (charge J fs vs p.1 - charge J fs vs H) + 2*prices fs (across z d.2) := by
  intro M J ds B m f l r pair low high H fs u pin vs rep tree
  obtain ⟨p,mp,d,md,lo,hi,_⟩ :=
    local_pivot sc rp nd sm lim sel count l r pair low high u pin vs rep
  exact ⟨p,mp,d,md,lo,hi,linked_route sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
