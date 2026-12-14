import Orienteering.BandContactLine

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
def contactFee (J : Instance V) (fs : List (Frame V)) (H F : Pairs V)
    (vs : List V) (c : Rat) (v : V) :=
  2*c+(charge J fs vs F-charge J fs vs H)+2*Pivot.Contact.loss (Growth.Completion.keep J F fs) fs v

private theorem contact_arithmetic {w a b c d g h e v t l k f j r p z : Rat}
    (le : w ≤ min (2*a+2*c-g) (2*b+2*d+v+2*t-h))
    (hi : a ≤ j+e+2*l*(f-k)+2*r)
    (lo : b = p+2*l*(z-k)) (price : p ≤ j+e) (below : z < k) (above : k ≤ f) :
    (f-k)*(h-2*d-v-2*t)+(k-z)*(g-2*c-4*r) ≤ (f-z)*(2*(j+e)-w) := by
  have costs : w ≤ (2*(j+e))+(2*d-h+v)+2*t-4*l*(k-z) ∧
      w ≤ (2*(j+e))+(2*c-g)+4*l*(f-k)+4*r := by
    change w ≤ if 2*a+2*c-g ≤ 2*b+2*d+v+2*t-h then _ else _ at le
    split at le <;> grind
  have eq := cancel below above costs.1 costs.2
  grind

theorem contact_savings (sc : Scales (extra+3) (variationFactor q) E)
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
    ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
    let k := reward I x y xs
    let fs := (Growth.run J B l).periods
    lower J d < k → k ≤ value J d.1 → k ≤ f r →
    ∃ w ∈ trial sc I a R x y, k ≤ reward I x y w ∧
      (f r-k)*(total (metric I) H-contactFee J fs H p.1 vs c d.2) +
        (k-lower J d)*rightSaving I J G x m C ≤
      (f r-lower J d)*(2*(length I x y xs+beta R/8)-length I x y w) := by
  intro M J ds B m l r pair H G f ys coverY treeY u pin vs rep tree p mp d md k fs lo hi high
  obtain ⟨z,mz,pr,_,fee⟩ := contact_line sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md
  let lb := 2*line J x y B M ds m l vs (lower J d) + 2*c +
    (charge J fs vs p.1 - charge J fs vs H) + 2*Pivot.Contact.loss (Growth.Completion.keep J p.1 fs) fs d.2 - total (metric I) H
  have below : length I x y z ≤ lb := by unfold lb; grind
  obtain ⟨w,mw,got,len⟩ := cheaper (right_bound sc rp nd sm lim sel count r (ends pair).2 ys coverY treeY)
    ⟨z,mz,pr,below⟩
  have re : k ≤ min (f r) (value J d.1) := by
    change k ≤ if f r ≤ value J d.1 then _ else _
    split <;> assumption
  refine ⟨w,mw,Rat.le_trans re got,?_⟩
  have a := at_comparison rp nd sm lim sel l r pair ys coverY
  have b := Rebate.slope J x y B M ds m l vs (lower J d) k
  have h := line_le rp nd sm lim sel l (nonneg_rates J B x (ends pair).1) vs rep
  simp only [rightBound,lb] at len
  have out := contact_arithmetic len a b h lo high
  unfold contactFee rightSaving
  grind


end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
