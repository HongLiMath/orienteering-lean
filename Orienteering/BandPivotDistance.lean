import Orienteering.BandPivotRoom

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

/-- A distance bound for the particular quota crossing. The only
distance involving the deletion is from the deleted vertex to an
arbitrary permanent vertex, with the latter chosen after the walk. -/
theorem geometry (sc : Scales (extra+3) (variationFactor q) E)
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
    let G := rowArcs J x B M ds m r
    ∀ u, B u → ∀ vs c, Covers J B H vs → TreeCost J B vs c →
    ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      lower J d < reward I x y xs ∧ reward I x y xs ≤ value J d.1 ∧
      ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
      ∀ z, B z → length I x y w + total (metric I) H ≤ 2*length I x y xs +
        4*l*(lower J d - reward I x y xs)+2*c+2*(beta R/8)+
        prior J u (order J x y B H G r) + 2*J.d z d.2 := by
  intro M J ds B m f l r pair low high H G u pin vs c rep tree
  obtain ⟨⟨F,K⟩,mp,d,md,lo,hi,w,mw,rw,bill⟩ :=
    local_pivot sc rp nd sm lim sel count l r pair low high u pin vs rep
  have lp := nonneg_rates J B x (ends pair).1
  have hist := (record J B lp).1
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  have legal : (zoneOf M B).Legal (steps x y xs) := channel_steps all
  have paired := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal (mark_start x y x y ds) lp (cap_bound J x) (Nat.succ_pos m)).1
  have det := prior_le (H:=H) (vs:=order J x y B H G r)
    (F:=F) (G:=K) hist (rep.paths paired) pin (rep u pin) mp
  have cap := tree.bound hist
  refine ⟨(F,K),mp,d,md,lo,hi,w,mw,rw,?_⟩
  intro z hz
  have price := hist.feasible z d.2
  specialize bill z hz
  dsimp only [H,G,J,B,m,ds,M] at price cap bill det ⊢
  grind

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
