import Orienteering.BandCommonInserted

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

private theorem arithmetic_local {w b g d e f t s c k n : Rat}
    (h : w+b ≤ 2*g+2*c+d+2*e) (le : g ≤ t+n) (fee : 2*c+d+2*e ≤ k)
    (pay : k+f+s+2*n ≤ b) : w+f+s ≤ 2*t := by grind

theorem localized (sc : Scales (extra+3) (variationFactor q) E)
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
    let old := Growth.Completion.keep J H fs
    (∀ v ∈ front, ∃ z, B z ∧
      2*c + Rebate.prefixPeak J old l u front + 4*prices fs (across z v) +
        (I.d a y-I.d a x)+targetSaving I a R x y xs+2*(beta R/8) ≤ total (metric I) H) →
    Success sc I a R x y xs := by
  intro M J ds B m f l r pair H G fs u pin front back eq k low reach vs rep tree old fees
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
  obtain ⟨w,mw,re,bill⟩ := line_route sc rp nd sm lim sel count l r pair u pin vs rep tree p whole d md
  obtain ⟨v,mem,localBound⟩ :=
    local_fee (F:=p.1) (G:=p.2) J pin fixed lp mp tree
  obtain ⟨z,mark,pay⟩ := fees v mem
  have ub := Rat.le_trans (line_mono J x y B M ds m lp vs (Rat.le_of_lt lo))
    (line_le rp nd sm lim sel l lp vs rep)
  have enough := arithmetic_local (bill z mark) ub (localBound y d md z mark) pay
  exact ⟨w,mw,afford rp enough,Rat.le_trans hi re⟩

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
