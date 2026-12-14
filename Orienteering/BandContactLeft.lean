import Orienteering.BandContactCross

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

/-- Use all of the actual saving on the left route. The right flow
only determines the insertion order. -/
theorem contact_left (sc : Scales (extra+3) (variationFactor q) E)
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
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
    let k := reward I x y xs
    let fs := (Growth.run J B l).periods
    k ≤ value J d.1 →
    (I.d a y - I.d a x) + targetSaving I a R x y xs + 2*(beta R/8) +
        contactFee J fs H p.1 vs c d.2 ≤ total (metric I) H + 4*l*(k-lower J d) →
    Success sc I a R x y xs := by
  intro M J ds B m l r pair H u pin vs rep tree p mp d md k fs hi pay
  obtain ⟨w,mw,re,_,le⟩ := contact_line sc rp nd sm lim sel count l r pair
    u pin vs rep tree p mp d md
  have eq := Rebate.slope J x y B M ds m l vs (lower J d) k
  have bound := line_le rp nd sm lim sel l (nonneg_rates J B x (ends pair).1) vs rep
  unfold contactFee at pay
  have cap {w e d b j g a c t z l k u s : Rat}
      (pay : d+s+2*e+(2*c+j+2*z) ≤ b+4*l*(k-u))
      (le : w+b ≤ 2*g+2*c+j+2*z) (shift : g = a+2*l*(u-k))
      (cost : a ≤ t+e) : w+d+s ≤ 2*t := by grind
  exact ⟨w,mw,afford rp (cap pay le eq bound),Rat.le_trans hi re⟩

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
