import Orienteering.BandPrefixFirst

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
namespace Prefix
variable {entry : Rat × Rat} {quotes : List (Rat × Rat)}

/-- The first new prize may overshoot the quota by any amount.
The selected walk physically retains the old visits in the disk. -/
theorem first_paid (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (blocked : ¬ Scales.CanSeparate I a R (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    let old := Growth.Completion.keep J H fs
    ∀ v rest, order J x y B H G r = v::rest → v ∉ old →
    firstFee I J x y v l (promoted J H (extend H x v) fs) ≤ allowance I a x y R →
    ∃ w ∈ trial sc I a R x y, Affordable I a R x y xs w ∧
      value J (v::old) ≤ reward I x y w ∧ (∀ z ∈ v::old, M z → z ∈ route x y w) := by
  intro M J ds B m l r pair H G fs old v rest eq miss ok
  have pos := nonneg_rates J B x (ends pair).1
  have fixed : B x := mark_start ..
  obtain ⟨d,md,id,cover,le⟩ := at_first J fixed y pos H v miss
  obtain ⟨w,mw,gain,vis,bill⟩ :=
    single_view sc rp nd sm lim l r pair x fixed [v] rest eq (H,extend H x v) (.head _) d md
  have geom := Returns.blocked_bound blocked (Rat.le_of_lt rp) (fun _ => Rat.le_refl)
  exact ⟨w,mw,spend rp geom (Rat.le_trans (first_le I J x y pos id le) ok) bill,
    Rat.le_trans (value_mono J (fun _ m => cover m)) gain,fun z mz => vis z (cover mz)⟩

theorem right_paid (sc : Scales (extra+3) (variationFactor q) E)
    (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (blocked : ¬ Scales.CanSeparate I a R (route x y xs)) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y []
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    let H := rowArcs J x B M ds m l
    let G := rowArcs J x B M ds m r
    f l < f r →
    let right := route x y (rightWalk J x y B G r)
    let front := order J x y B H G r
    ∀ u, u = x ∨ u = y →
    prefixFee I J x y u l front ≤ allowance I a x y R →
    ∃ w ∈ trial sc I a R x y, Affordable I a R x y xs w ∧ f r ≤ reward I x y w ∧
      (∀ z, z ∈ right ∨ onPath H z → M z → z ∈ route x y w) := by
  intro M J ds B m f l r pair H G rise right front u base fee
  obtain ⟨w,mw,gain,vis,bill⟩ := entire_right sc rp nd sm lim l r pair rise u base
  have geom := Returns.blocked_bound blocked (Rat.le_of_lt rp) (fun _ => Rat.le_refl)
  exact ⟨w,mw,spend rp geom fee bill,gain,vis⟩

end Prefix
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
