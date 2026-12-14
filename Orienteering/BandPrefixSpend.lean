import Orienteering.BandPrefixBudget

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

private theorem fee_sum {a b c d e f : Rat} (h : a ≤ b+c+d+e+f) :
    a ≤ b+c+(d+e+f) := by grind

/-- The last insertion is free. Only the deletion that straddles the
requested reward has to be considered. -/
theorem prefix_spend (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (geom : 4*(I.d a y-I.d a x) ≤ 2*length I x y xs + R) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ front back, order J x y B H G r = front ++ back →
    ∀ target, f l < target →
    (∃ p ∈ loop H u front, target ≤ value J (promoted J p.1 p.2 fs)) →
    (∀ p ∈ loop H u front, crosses J fs target p →
      ∀ d ∈ views J x y B l p.1 p.2, lower J d < target → target ≤ value J d.1 →
        leafFee I J x y u l front d ≤ allowance I a x y R) →
    ∃ w ∈ trial sc I a R x y, Affordable I a R x y xs w ∧ target ≤ reward I x y w := by
  intro M J ds B m f l r pair H G fs u pin front back eq target low reach pay
  obtain ⟨p,mp,cr,d,md,lo,hi,w,mw,gain,bill⟩ :=
    prefix_direct sc rp nd sm lim l r pair u pin front back eq target low reach
  exact ⟨w,mw,spend rp geom (pay p mp cr d md lo hi) (fee_sum bill),Rat.le_trans hi gain⟩

private theorem three_parts {l k k₀ r a b D : Rat}
    (lp : 0 ≤ l) (lo : k < r)
    (one : 4*l*(r-k₀) ≤ D) (two : a ≤ D) (three : 2*b ≤ D) :
    4*l*(k-k₀)+a+2*b ≤ 3*D := by
  have h := Rat.mul_le_mul_of_nonneg_left (show k-k₀ ≤ r-k₀ by grind) lp
  grind

theorem prefix_near (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (blocked : ¬ Scales.CanSeparate I a R (route x y xs))
    (far : ∃ z ∈ route x y xs, 6*R < I.d x z)
    (big : 6*R ≤ I.d a y-I.d a x) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ front back, order J x y B H G r = front ++ back →
    ∀ target, f l < target →
    (∃ p ∈ loop H u front, target ≤ value J (promoted J p.1 p.2 fs)) →
    let part := (I.d a y-I.d a x)/4
    4*l*(target-reward I x y []) ≤ part → prior J u front ≤ part →
    (∀ p ∈ loop H u front, crosses J fs target p →
      ∀ d ∈ views J x y B l p.1 p.2, lower J d < target → target ≤ value J d.1 →
        2*nearLeaf J x y d ≤ part) →
    ∃ w ∈ trial sc I a R x y, Affordable I a R x y xs w ∧ target ≤ reward I x y w := by
  intro M J ds B m f l r pair H G fs u pin front back eq target low reach part one two three
  have geom := Returns.blocked_bound blocked (Rat.le_of_lt rp) (fun _ => Rat.le_refl)
  have pos := nonneg_rates J B x (ends pair).1
  apply prefix_spend sc rp nd sm lim geom l r pair u pin front back eq target low reach
  intro p mp cr d md lo hi
  exact Rat.le_trans (three_parts pos lo one two (three p mp cr d md lo hi))
    (allowance_long rp lim far big)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
