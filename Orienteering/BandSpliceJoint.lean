import Orienteering.BandSpliceReach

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

theorem pivot (sc : Scales (extra+3) (variationFactor q) E)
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
    ∀ u, B u → ∀ vs, Covers J B H vs →

    ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      lower J d < reward I x y xs ∧ reward I x y xs ≤ value J d.1 ∧
      ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
      length I x y w + total (metric I) H ≤ 2*length I x y xs +
        4*l*(lower J d - reward I x y xs)+4*prices fs (met (members vs))+2*(beta R/8)+
        (charge J fs vs p.1 - charge J fs vs H) := by
  intro M J ds B m f l r pair low high H fs u pin vs rep
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  let Z := zoneOf M B
  let G := rowArcs J x B M ds m r
  have fixed : B x := mark_start ..
  have last : B y := by simp [B,mark]
  have lp := nonneg_rates J B x (ends pair).1
  have up := nonneg_rates J B x (ends pair).2
  have legal : Z.Legal (steps x y xs) := channel_steps all
  have left := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixed lp (cap_bound J x) (Nat.succ_pos m)).1
  have right := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixed up (cap_bound J x) (Nat.succ_pos m)).1
  have hi : reward I x y xs ≤ reward J x y (rightWalk J x y B G r) :=
    Rat.le_trans high (right_prize sel right up J)
  obtain ⟨⟨F,K⟩,mp,cr⟩ := loop_jump fixed pin (record J B lp).1 (Growth.connected J lp fixed)
    (H:=H) low hi (right_cover fixed last J H G r)
  obtain ⟨_,_,i,j,mv⟩ := loop_valid (F:=F) (G:=K)
    (Euler.transfer (Euler.base x y qs) left.net) (rep.paths left) pin (rep u pin) mp
  obtain ⟨d,md,a₁,a₂⟩ := find_view mv fixed y lp cr
  exact ⟨(F,K),mp,d,md,a₁,a₂,view_route sc rp nd sm lim sel count l r pair u pin vs rep (F,K) mp d md⟩

/-- In particular, the first proposed vertex may supply the entire
shortfall, even when the right solution has a long remaining suffix. -/
theorem free_first (sc : Scales (extra+3) (variationFactor q) E)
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
    f l < reward I x y xs →
    let H := rowArcs J x B M ds m l
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ vs, Covers J B H vs →

    let K := rowArcs J x B M ds m r
    ∀ v rest, order J x y B H K r = v::rest →
    reward I x y xs ≤ value J (v :: Growth.Completion.keep J H fs) →
    ∃ d ∈ views J x y B l H (extend H u v),
      lower J d < reward I x y xs ∧ reward I x y xs ≤ value J d.1 ∧
      ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
      length I x y w + total (metric I) H ≤ 2*length I x y xs +
        4*l*(lower J d - reward I x y xs)+4*prices fs (met (members vs))+2*(beta R/8) := by
  intro M J ds B m f l r pair low H fs u pin vs rep K v rest eq high
  have fix : B x := mark_start ..
  have lp := nonneg_rates J B x (ends pair).1
  have mv := extend_insert (H:=H) J (.inl pin) v
  have inc := promoted_union lp fix mv
  have ht := Rat.le_trans high (value_mono J (fun _ m => inc m))
  obtain ⟨d,md,a₁,a₂⟩ := find_view mv fix y lp (r:=reward I x y xs) ⟨low,ht⟩
  have mp : (H,extend H u v) ∈ changes J x y B M ds m l r u := by
    change _ ∈ loop H u (order J x y B H K r)
    rw [eq]
    exact .head _
  obtain ⟨w,mw,re,le⟩ := view_route sc rp nd sm lim sel count l r pair u pin vs rep _ mp d md
  refine ⟨d,md,a₁,a₂,w,mw,re,?_⟩
  dsimp only at le
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
