import Orienteering.BandCommonMix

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

/-- A single listed walk has the target reward. Its excess over the
common term is bounded by the linear interpolation of the two costs.
The denominator f r - lower J d is strictly positive. -/
theorem interpolation (sc : Scales (extra+3) (variationFactor q) E)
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
    ∀ z, B z →
    let k := reward I x y xs
    let fs := (Growth.run J B l).periods
    f l < k → k ≤ f r →
    ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      lower J d < k ∧ k ≤ value J d.1 ∧
      ∃ w ∈ trial sc I a R x y, k ≤ reward I x y w ∧
      (f r-lower J d)*(length I x y w-base J x y B l k) ≤
        (f r-k)*(bill J fs p.1 vs c + 2*prices fs (across z d.2)) +
        (k-lower J d)*(bill J fs G ys C + 8*Param.error J.vertices.length (mesh J x m)) := by
  intro M J ds B m l r pair H G f ys coverY treeY u pin vs rep tree z fixed k fs low high
  obtain ⟨p,mp,d,md,lo,hi,_⟩ :=
    local_pivot sc rp nd sm lim sel count l r pair low high u pin vs rep
  obtain ⟨w,mw,got,a,b⟩ := same_walk sc rp nd sm lim sel count l r pair ys coverY treeY
    u pin vs rep tree p mp d md z fixed k
  have large := (overlap low high lo hi).2.1
  exact ⟨p,mp,d,md,lo,hi,w,mw,Rat.le_trans large got,cancel lo high a b⟩

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
