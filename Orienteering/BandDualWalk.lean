import Orienteering.BandDualJoin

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
/-- The two flows, forests and component partitions can differ.
No link, price or affordability hypothesis is needed for this estimate. -/
theorem adjacent_walk (sc : Scales (extra+3) (variationFactor q) E)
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
    let G := rowArcs J x B M ds m r
    let vs := marks J B x
    let bill := fun K => joinCost J K x (J.vertices.filter B)
    ∃ p ∈ changes J x y B M ds m l r x, ∃ d ∈ views J x y B l p.1 p.2,
      max (f l) (lower J d) < reward I x y xs ∧ reward I x y xs ≤ min (f r) (value J d.1) ∧
      ∃ w ∈ trial sc I a R x y, reward I x y xs ≤ reward I x y w ∧
        length I x y w ≤ min (rightBound I J x y B M ds m r vs (bill G))
          (leftBound I J x y B M ds m l vs (bill H) x p.1 d) := by
  intro M J ds B m f l r pair low high H G vs bill
  have fixed : B x := mark_start ..
  have old := mark_cover J H B x
  have new := mark_cover J G B x
  obtain ⟨_,tree⟩ := mark_links J H fixed
  obtain ⟨_,next⟩ := mark_links J G fixed
  obtain ⟨p,mp,d,md,lo,hi,_⟩ :=
    local_pivot sc rp nd sm lim sel count l r pair low high x fixed vs old
  obtain ⟨smaller,larger,_⟩ := overlap low high lo hi
  obtain ⟨w,mw,got,cost⟩ := both_bounds sc rp nd sm lim sel count l r pair
    vs new next x fixed vs old tree p mp d md x fixed
  exact ⟨p,mp,d,md,smaller,larger,w,mw,Rat.le_trans larger got,cost⟩

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
