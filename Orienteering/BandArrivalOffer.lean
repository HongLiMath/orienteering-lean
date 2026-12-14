import Orienteering.BandArrivalSinglePaid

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
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

variable {T : List V} {gs : List (Frame V)}

private theorem shift {r l f k a b j p t e : Rat}
    (high : k ≤ f) (gain : 0 ≤ e)
    (pay : (f-k)*(j-a) ≤ (k-(t-e))*(b-2*r))
    (fee : p ≤ j-4*l*e)
    (no : ¬ 2*r+4*l*(f-k) ≤ b) :
    (f-k)*(p-a) ≤ (k-t)*(b-2*r) := by
  have a := Rat.mul_le_mul_of_nonneg_left fee (show 0 ≤ f-k by grind)
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.not_le.mp no)) gain
  grind

theorem into_offer (I : Instance V) (a x y : V) (R k saving : Rat) (qs : Pairs V) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ ys, Covers J B G ys → Pivot.Links J B G ys ψ C →
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
    ∀ i v, Insert J B p.1 p.2 i v → v ∈ order J x y B H G r →
    ∀ z, B z → lower J d < k → k ≤ value J d.1 → k ≤ f r →
    (f r-k)*(via J H p.1 z v c - reserve I J x y qs H) ≤
      (k-(lower J d-gain J fs H p.2))*(reserve I J x y qs G-2*C) →
    Supports I x y R k qs ∨ ContactOffer I a x y R k saving qs := by
  intro M J ds B m l r pair H G fs f ys coverY treeY u pin vs rep tree p mp d md
    i v ins mv z fixed lo hi high pay
  by_cases ok : 2*C + 4*l*(f r-k) ≤ reserve I J x y qs G
  · exact .inl (.inl ⟨l,r,(ends pair).2,.inr pair,high,ys,ψ,C,coverY,treeY,ok⟩)
  have base : B x := mark_start ..
  have lp := nonneg_rates J B x (ends pair).1
  have bound := Rat.le_trans (wait_bound ins base y lp md H vs c)
    (single base pair tree mp ins mv fixed md).1
  exact .inr ⟨l,r,pair,u,pin,vs,φ,c,rep,tree,p,mp,d,md,hi,.inr
    ⟨lo,high,ys,ψ,C,coverY,treeY,shift high (gain_nonneg J fs H p.2) pay bound ok⟩⟩

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
