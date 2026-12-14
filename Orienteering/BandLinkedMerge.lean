import Orienteering.BandLinkedRise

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
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}


/-- A sufficient payment test for two changing rows. A cheap right
solution may pay for deletions whose left prefix is expensive, and vice
versa. The test deliberately has no quota argument. -/
theorem patch_pair (I J : Instance V) (x y a : V) (B M : V → Bool) (ds : Pairs V)
    (m : Nat) (R saving l r : Rat) :
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let f := level J B x (zoneOf M B) ds (m+1)
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ vs φ c, Covers J B H vs → Pivot.Links J B H vs φ c →
    ∀ ys ψ C, Covers J B G ys → Pivot.Links J B G ys ψ C →
    (∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
      let lo := max (f l) (lower J d)
      let hi := min (f r) (value J d.1)
      lo < hi →
      let common := I.d a y - I.d a x + saving
      (2*C + common + 6*(beta R/8) + 4*l*(f r - lo) ≤ total (metric I) G) ∨
      ∃ z, B z ∧ 2*c + common + 2*(beta R/8) + 4*l*(lower J d - lo) +
        (charge J fs vs p.1 - charge J fs vs H) + 2*prices fs (across z d.2) ≤ total (metric I) H) →
    Patches I J a x y B M ds m R saving l r := by
  intro H G f fs u pin vs φ c rep links ys ψ C rep' links' cover
  refine ⟨u,pin,?_⟩
  intro p mp d md lo hi valid
  have a₁ : hi ≤ f r := by
    change (if f r ≤ value J d.1 then f r else value J d.1) ≤ f r
    split <;> grind
  have a₂ : hi ≤ value J d.1 := by
    change (if f r ≤ value J d.1 then f r else value J d.1) ≤ value J d.1
    split <;> grind
  rcases cover p mp d md valid with close|⟨z,hz,cheap⟩
  · refine ⟨_,.inl (.inl ⟨ys,ψ,C,rep',links',rfl⟩),⟨Rat.le_trans (Rat.le_of_lt valid) a₁,?_⟩,a₁⟩
    simp only [ordinaryLink]
    dsimp only [G,f,lo] at close ⊢
    grind
  refine ⟨_,.inl (.inr ⟨u,pin,vs,φ,c,rep,links,p,mp,d,md,z,hz,rfl⟩),
    ⟨Rat.le_trans (Rat.le_of_lt valid) a₂,?_⟩,a₂⟩
  simp only [adjustedLink]
  dsimp only [H,fs,lo] at cheap ⊢
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
