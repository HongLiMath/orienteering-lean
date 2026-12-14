import Orienteering.BandContactOffers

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
theorem wait_success (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ extra/2+1) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ front back, order J x y B H G r = front ++ back →
    let k := reward I x y xs
    f l < k →
    (∃ p ∈ loop H u front, k ≤ value J (promoted J p.1 p.2 fs)) →
    ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    (∀ p ∈ loop H u front,
      value J (Growth.Completion.keep J p.1 fs) < k →
      k ≤ value J (promoted J p.1 p.2 fs) →
      ∀ i v, Insert J B p.1 p.2 i v →
      (I.d a y-I.d a x) + targetSaving I a R x y xs + 2*(beta R/8) +
        waitFee J fs H p.1 vs c v ≤ total (metric I) H) →
    Success sc I a R x y xs := by
  intro M J ds B m f l r pair H G fs u pin front back eq k low reach vs rep tree fees
  have fixed : B x := mark_start ..
  have lp := nonneg_rates J B x (ends pair).1
  have legal : (zoneOf M B).Legal (steps x y xs) :=
    channel_steps (on_disk nd (Rat.le_of_lt rp) sm lim)
  have left := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixed lp (cap_bound J x) (Nat.succ_pos m)).1
  obtain ⟨p,mp,cr,_,i,j,mv⟩ := prefix_cross (record J B lp).1 (Growth.connected J lp fixed)
    fixed pin (Euler.transfer (Euler.base x y qs) left.net) (rep.paths left) (rep u pin) low reach
  have whole : p ∈ changes J x y B M ds m l r u := by
    change p ∈ loop H u (order J x y B H G r)
    rw [eq]
    exact loop_sub H u front back mp
  obtain ⟨d,md,lo,hi⟩ := find_view mv fixed y lp cr
  apply contact_left sc rp nd sm lim sel count l r pair u pin vs rep tree p whole d md hi
  have fee := fees p mp cr.1 cr.2 i j mv
  have small := wait_bound mv fixed y lp md H vs c
  have diff := Rat.mul_nonneg (show 0 ≤ 4*l by grind)
    (show 0 ≤ k - lower J d by grind)
  grind

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
