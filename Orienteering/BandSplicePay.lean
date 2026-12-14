import Orienteering.BandSplicePrefix
import Orienteering.BandSourceTests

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

open Transport

/-- A directly checkable comparison of the insertion charges with the
length of the computed flow. The required saving is supplied separately. -/
def Fits (I J : Instance V) (a x y : V) (B M : V → Bool) (ds : Pairs V)
    (m : Nat) (R saving l r : Rat) :=
  let H := rowArcs J x B M ds m l
  let fs := (Growth.run J B l).periods
  ∃ u, B u ∧ ∃ vs, Covers J B H vs ∧
    ∀ p ∈ changes J x y B M ds m l r u,
      4*prices fs (met (members vs)) + (charge J fs vs p.1 - charge J fs vs H) +
        2*(beta R/8) + (I.d a y-I.d a x) + saving ≤ total (metric I) H

omit [DecidableEq V] in
theorem afford (pos : 0 < R) {w : List V}
    (paid : length I x y w + (I.d a y-I.d a x) + targetSaving I a R x y xs ≤
      2*length I x y xs) : Affordable I a R x y xs w := by
  have third : R/3*3 = R := Rat.div_mul_cancel (by decide)
  unfold targetSaving at paid
  split at paid
  · exact ⟨by grind,fun _ => paid⟩
  next no => exact ⟨by grind,fun hit => False.elim (no hit)⟩

theorem success (sc : Scales (extra+3) (variationFactor q) E)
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
    Fits I J a x y B M ds m R (targetSaving I a R x y xs) l r →
    Success sc I a R x y xs := by
  intro M J ds B m f l r pair low high ok
  obtain ⟨u,pin,vs,rep,all⟩ := ok
  obtain ⟨p,mp,w,mem,re,le⟩ := interpolate sc rp nd sm lim sel count l r pair low high u pin vs rep
  have pay := all p mp
  refine ⟨w,mem,afford rp ?_,re⟩
  grind

theorem via_prior (sel : Selection I a R (route x y xs) qs)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let H := rowArcs J x B M ds m l
    let H' := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    0 ≤ l → B u → Covers J B H vs →
    4*prices fs (met (members vs)) + prior J u (order J x y B H H' r) +
      2*(beta R/8) + (I.d a y-I.d a x) + targetSaving I a R x y xs ≤ total (metric I) H →
    Fits I J a x y B M ds m R (targetSaving I a R x y xs) l r := by
  intro M J ds B m H H' fs lp pin rep room
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  have legal : (zoneOf M B).Legal (steps x y xs) := channel_steps all
  have pair := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal (mark_start x y x y ds) lp (cap_bound J x) (Nat.succ_pos m)).1
  refine ⟨u,pin,vs,rep,?_⟩
  rintro ⟨F,G⟩ mp
  have le := prior_le (H:=H) (J:=J) (vs:=order J x y B H H' r)
    (F:=F) (G:=G) (record J B lp).1 (rep.paths pair) pin (rep u pin) mp
  change charge J fs vs F - charge J fs vs H ≤ prior J u (order J x y B H H' r) at le
  dsimp only
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
