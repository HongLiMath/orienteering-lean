import Orienteering.BandCommonPrefix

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

private theorem realized {f u k a b c g t w v s p r j e h x : Rat}
    (pos : 0 ≤ e) (err : x ≤ e)
    (lh : s+6*e+p+a ≤ h) (rg : s+6*e+p+b ≤ g)
    (low : u < k) (high : k ≤ f)
    (ok : (f-k)*(2*c+j+2*v-a) ≤ (k-u)*(b-2*r))
    (le : (f-k)*(h-2*c-j-2*v)+(k-u)*(g-2*r-4*x) ≤
      (f-u)*(2*(t+e)-w)) :
    w+p+s ≤ 2*t := by
  have left : p+s+2*e+a ≤ h := by grind
  have right : p+s+2*e+b+4*x ≤ g := by grind
  have l := Rat.mul_le_mul_of_nonneg_left left (show 0 ≤ f-k by grind)
  have m := Rat.mul_le_mul_of_nonneg_left right (show 0 ≤ k-u by grind)
  apply Rat.le_of_mul_le_mul_left _ (show 0 < f-u by grind)
  grind

theorem reserve_success (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1)
    (small : Scales.outside R < Transport.span I qs)
    (big : Strip.Hit I a R (route x y xs) → R ≤ Transport.span I qs) :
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
    lower J d < k → k ≤ value J d.1 → k ≤ f r →
    (f r-k)*(insertion J fs H p.1 vs c z d.2 - reserve I J x y qs H) ≤
      (k-lower J d)*(reserve I J x y qs G-2*C) →
    Success sc I a R x y xs := by
  intro M J ds B m l r pair H G f ys coverY treeY u pin vs rep tree p mp d md z fixed k fs lo hi high pay
  obtain ⟨w,mw,gain,cost⟩ := both_savings sc rp nd sm lim sel count l r pair
    ys coverY treeY u pin vs rep tree p mp d md z fixed lo hi high
  have left := (room rp nd sm lim sel small big l (nonneg_rates J B x (ends pair).1)).2
  have right := (room rp nd sm lim sel small big r (nonneg_rates J B x (ends pair).2)).2
  have nn := (beta_small rp).1
  have pos : 0 ≤ beta R/8 := by
    have eq : beta R/8*8 = beta R := Rat.div_mul_cancel (by decide)
    grind
  exact ⟨w,mw,afford rp (realized pos (Whole.grid I x nn) left right lo high pay cost),gain⟩

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
