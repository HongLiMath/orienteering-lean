import Orienteering.BandDualBounds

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

/-- A single walk realizes both minima. Either witness already
covers the smaller reward. Choose the cheaper of the two walks. -/
theorem cheaper {Q : List (List V)} {q₁ q₂ b₁ b₂ : Rat}
    (left : ∃ w ∈ Q, q₁ ≤ reward I x y w ∧ length I x y w ≤ b₁)
    (right : ∃ w ∈ Q, q₂ ≤ reward I x y w ∧ length I x y w ≤ b₂) :
    ∃ w ∈ Q, min q₁ q₂ ≤ reward I x y w ∧ length I x y w ≤ min b₁ b₂ := by
  obtain ⟨u,mu,ru,lu⟩ := left
  obtain ⟨v,mv,rv,lv⟩ := right
  by_cases low : b₁ ≤ b₂
  · refine ⟨u,mu,?_,?_⟩
    · change (if q₁ ≤ q₂ then q₁ else q₂) ≤ _
      split <;> grind
    · change _ ≤ if b₁ ≤ b₂ then b₁ else b₂
      rw [if_pos low]; exact lu
  refine ⟨v,mv,?_,?_⟩
  · change (if q₁ ≤ q₂ then q₁ else q₂) ≤ _
    split <;> grind
  · change _ ≤ if b₁ ≤ b₂ then b₁ else b₂
    rw [if_neg low]; exact lv

theorem both_bounds (sc : Scales (extra+3) (variationFactor q) E)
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
    ∃ w ∈ trial sc I a R x y, min (f r) (value J d.1) ≤ reward I x y w ∧
      length I x y w ≤ min (rightBound I J x y B M ds m r ys C)
        (leftBound I J x y B M ds m l vs c z p.1 d) := by
  intro M J ds B m l r pair H G f ys coverY treeY u pin vs rep tree p mp d md z fixed
  apply cheaper (right_bound sc rp nd sm lim sel count r (ends pair).2 ys coverY treeY)
  obtain ⟨w,mw,gain,le⟩ := line_route sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md
  refine ⟨w,mw,gain,?_⟩
  specialize le z fixed
  simp only [leftBound]
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
