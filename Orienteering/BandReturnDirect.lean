import Orienteering.BandReturnLine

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

private theorem rearrange {u h L f p q l d b : Rat} (len : d ≤ h) (pay : p ≤ d+b)
    (bill : u ≤ 2*q+2*0-h) (mv : q = p+2*l*(f-L)) : u ≤ d+4*l*(f-L)+2*b := by
  grind

private theorem shift_line {h a l k z p s y : Rat} :
    h+2*(a+l*(k-z)-p-s) = h+2*(a+l*(y-z)-p-s)+2*l*(k-y) := by grind

theorem unaugmented (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ r ∈ rates J B x m,
      ∃ w ∈ trial sc I a R x y, f r ≤ reward I x y w ∧
        length I x y w ≤ I.d x y + 4*r*(f r-reward I x y []) + 2*(beta R/8) := by
  intro M J ds B m f r mem
  let G := rowArcs J x B M ds m r
  have sel : Selection I a R (route x y xs) [] := ⟨by simp,by simp,.nil⟩
  obtain ⟨rep,len,pay⟩ := endpoint_line rp nd sm lim r (nonneg_rates J B x mem)
  have fixed : B x := mark_start ..
  obtain ⟨w,mw,re,ub⟩ := right_bound sc rp nd sm lim sel (Nat.zero_le _) r mem [x]
    rep (.start x fixed)
  refine ⟨w,mw,re,?_⟩
  have fee : length I x y w ≤ 2*line J x y B M ds m r [x] (f r) + 2*0 -
      total (metric I) G := ub
  have h : line J x y B M ds m r [x] (f r) =
      line J x y B M ds m r [x] (reward I x y []) + 2*r*(f r-reward I x y []) := by
    exact shift_line
  exact rearrange len pay fee h

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
