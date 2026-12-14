import Orienteering.BandCommonReversal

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

/-- The weighted loss contains no price times a reward difference.
Here f r - lower J d > 0, including when f r is exactly the target. -/
theorem weighted (sc : Scales (extra+3) (variationFactor q) E)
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
    ∀ z, B z →
    let k := reward I x y xs
    let fs := (Growth.run J B l).periods
    let e := beta R/8
    lower J d < k → k ≤ value J d.1 → k ≤ f r →
    ∃ w ∈ trial sc I a R x y, k ≤ reward I x y w ∧
      (f r-lower J d)*(length I x y w + ((I.d a y-I.d a x)+Transport.span I qs/2)
        - 2*length I x y xs - 2*e) ≤
      (f r-k)*insertion J fs H p.1 vs c z d.2 + (k-lower J d)*(2*C+4*e) := by
  intro M J ds B m l r pair H G f ys coverY treeY u pin vs rep tree p mp d md z fixed k fs e lo hi high
  obtain ⟨w,mw,gain,cost⟩ := both_savings sc rp nd sm lim sel count l r pair
    ys coverY treeY u pin vs rep tree p mp d md z fixed lo hi high
  have lh := reversal rp nd sm lim sel l (nonneg_rates J B x (ends pair).1)
  have rg := reversal rp nd sm lim sel r (nonneg_rates J B x (ends pair).2)
  exact ⟨w,mw,gain,move lo high lh rg (Whole.grid I x (beta_small rp).1) cost⟩

theorem spend {w L D a s e u f k b c : Rat} (lo : u < k) (hi : k ≤ f)
    (paid : (f-k)*b+(k-u)*(2*c+4*e) ≤ (f-u)*(a-s-2*e))
    (len : (f-u)*(w+(D+a)-2*L-2*e) ≤ (f-k)*b+(k-u)*(2*c+4*e)) :
    w+D+s ≤ 2*L := by
  have pos : 0 < f-u := by grind
  have eq := Rat.le_of_mul_le_mul_left (Rat.le_trans len paid) pos
  grind

theorem success (sc : Scales (extra+3) (variationFactor q) E)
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
    ∀ z, B z →
    let k := reward I x y xs
    let fs := (Growth.run J B l).periods
    let e := beta R/8
    lower J d < k → k ≤ value J d.1 → k ≤ f r →
    (f r-k)*insertion J fs H p.1 vs c z d.2 + (k-lower J d)*(2*C+4*e) ≤
      (f r-lower J d)*(Transport.span I qs/2 - targetSaving I a R x y xs - 2*e) →
    Success sc I a R x y xs := by
  intro M J ds B m l r pair H G f ys coverY treeY u pin vs rep tree p mp d md z fixed k fs e lo hi high pay
  obtain ⟨w,mw,gain,cost⟩ := weighted sc rp nd sm lim sel count l r pair
    ys coverY treeY u pin vs rep tree p mp d md z fixed lo hi high
  exact ⟨w,mw,afford rp (spend lo high pay cost),gain⟩

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
