import Orienteering.BandContactWait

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

/-- There is a single, integral route at the quota crossing. One may
use the exact stopped charge or the pre-deletion waiting time of the
inserted vertex. No crossing, leaf or inserted vertex is an input. -/
theorem contact_cross (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ ys, Covers J B G ys → Pivot.Links J B G ys ψ C →
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    let k := reward I x y xs
    let fs := (Growth.run J B l).periods
    f l < k → k ≤ f r →
    ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      lower J d < k ∧ k ≤ value J d.1 ∧
      ∃ v ∈ order J x y B H G r, ∃ i, Insert J B p.1 p.2 i v ∧
      contactFee J fs H p.1 vs c d.2 ≤ waitFee J fs H p.1 vs c v ∧
      ∃ w ∈ trial sc I a R x y, k ≤ reward I x y w ∧
      (f r-k)*(total (metric I) H-contactFee J fs H p.1 vs c d.2) +
        (k-lower J d)*rightSaving I J G x m C ≤
      (f r-lower J d)*(2*(length I x y xs+beta R/8)-length I x y w) := by
  intro M J ds B m l r pair H G f ys coverY treeY u pin vs rep tree k fs low high
  obtain ⟨p,mp,d,md,lo,hi,_⟩ :=
    local_pivot sc rp nd sm lim sel count l r pair low high u pin vs rep
  obtain ⟨i,v,mem,step⟩ := inserted (F:=p.1) (G:=p.2) (front:=order J x y B H G r)
    (H:=H) J pin mp
  have fixed : B x := mark_start ..
  have le := wait_bound step fixed y (nonneg_rates J B x (ends pair).1) md H vs c
  exact ⟨p,mp,d,md,lo,hi,v,mem,i,step,le,contact_savings sc rp nd sm lim sel count l r pair
    ys coverY treeY u pin vs rep tree p mp d md lo hi high⟩

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
