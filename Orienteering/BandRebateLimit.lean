import Orienteering.BandRebatePrefix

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
namespace Rebate
open Classical
noncomputable section
variable {D : Prune.Region V} {d : List V × V}

private theorem discard {a b c d e f g h i j k : Rat} (le : a+b+4*c*(d-e) ≤ f+g+h+i)
    (nn : 0 ≤ c) (lt : e < d) (net : h ≤ j) (paid : g+j+i+k ≤ b) :
    a+k ≤ f := by
  have pos := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ d-e by grind) nn
  rw [Rat.mul_zero] at pos
  grind

theorem under_peak (sc : Scales (extra+3) (variationFactor q) E)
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
    f l < reward I x y xs → reward I x y xs ≤ f r →
    let H := rowArcs J x B M ds m l
    let fs := (Growth.run J B l).periods
    let old := Growth.Completion.keep J H fs
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    let front := order J x y B H (rowArcs J x B M ds m r) r
    ∀ bound, (∀ p ∈ loop H u front, ∀ d ∈ views J x y B l p.1 p.2,
      lower J d < f r → f l < value J d.1 →
      ∃ z, B z ∧ 2*prices fs (across z d.2) ≤ bound) →
    2*c + prefixPeak J old l u front + bound + (I.d a y-I.d a x) +
      targetSaving I a R x y xs + 2*(beta R/8) ≤ total (metric I) H →
    Success sc I a R x y xs := by
  intro M J ds B m f l r pair low high H fs old u pin vs rep tree front bound leaves pay
  obtain ⟨p,mp,d,md,lo,hi,w,mw,gain,_,len⟩ :=
    earned_walk sc rp nd sm lim sel count l r pair low high u pin vs rep tree
  have lt {a b c : Rat} (h : a < b) (k : b ≤ c) : a < c := by grind
  obtain ⟨z,fixed,close⟩ := leaves p mp d md (lt lo high) (lt low hi)
  have pos := nonneg_rates J B x (ends pair).1
  have pr := pruned (record J B pos).1 H
  have le := peak_bound (front:=front) (G:=p.2) (F:=p.1) J l old
    (pr.fixed pin) (fun _ h => pr.used h) mp
  have ok := discard (k:=(I.d a y-I.d a x) + targetSaving I a R x y xs + 2*(beta R/8))
    (len z fixed) pos lo le (by grind)
  exact ⟨w,mw,afford rp (by grind),Rat.le_trans hi gain⟩

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
