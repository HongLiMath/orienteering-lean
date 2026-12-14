import Orienteering.BandRebateTransfer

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

private theorem enlarge {w k b c d e f t u : Rat}
    (len : w+k ≤ 2*b+2*c+d+2*e) (pay : 2*b+d ≤ 2*f+t+4*u) :
    w+k ≤ 2*f+2*c+t+4*u+2*e := by grind

theorem transfer_route (sc : Scales (extra+3) (variationFactor q) E)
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
    let fs := (Growth.run J B l).periods
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    ∀ p ∈ changes J x y B M ds m l r u, ∀ d ∈ views J x y B l p.1 p.2,
    let old := Growth.Completion.keep J H fs
    ∃ C, p.1 = H ++ C ∧
    ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
      (∀ z ∈ d.1, M z → z ∈ route x y w) ∧
      ∀ z, B z →
      length I x y w + total (metric I) H ≤
        2*line J x y B M ds m l vs (value J old)+2*c + total (metric J) C +
        4*prices fs (uncovered old p.1 (after d)) + 2*prices fs (across z d.2) := by
  intro M J ds B m l r pair H fs u pin vs rep tree p mp d md old
  obtain ⟨C,eq⟩ := suffix (H:=H) (F:=p.1) (G:=p.2)
    (vs:=order J x y B H (rowArcs J x B M ds m r) r) (u:=u) mp
  obtain ⟨w,mw,gain,vis,len⟩ :=
    Prefix.line_visits sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md
  refine ⟨C,eq,w,mw,gain,vis,?_⟩
  have pos := nonneg_rates J B x (ends pair).1
  intro z fixed
  specialize len z fixed
  rw [eq] at len ⊢
  exact enlarge len (transfer J x y B M ds m pos C d tree)

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
