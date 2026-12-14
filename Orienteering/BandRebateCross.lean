import Orienteering.BandRebateSeen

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

private theorem amount {a b c f j k t g h l x y : Rat}
    (len : a+b ≤ 2*c+2*f+j+2*k) (net : j ≤ t)
    (debit : c = g+2*l*(x-y)) (com : g ≤ h) :
    a+b+4*l*(y-x) ≤ 2*h+2*f+t+2*k := by grind

theorem slope (J : Instance V) (x y : V) (A M : V → Bool) (ds : Pairs V) (m : Nat) (l : Rat)
    (vs : List V) (b h : Rat) :
    line J x y A M ds m l vs b = line J x y A M ds m l vs h + 2*l*(b-h) := by
  have shift {a b c d e l r t : Rat} :
      a+2*(b+l*(r-c)-d-e) = a+2*(b+l*(t-c)-d-e)+2*l*(r-t) := by grind
  exact shift

theorem earned_walk (sc : Scales (extra+3) (variationFactor q) E)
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
    ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      lower J d < reward I x y xs ∧ reward I x y xs ≤ value J d.1 ∧
      ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
        (∀ z ∈ d.1, M z → z ∈ route x y w) ∧
        ∀ z, B z → length I x y w + total (metric I) H + 4*l*(reward I x y xs-lower J d) ≤
          2*(length I x y xs+beta R/8)+2*c+netCost J old l H p.1+2*prices fs (across z d.2) := by
  intro M J ds B m f l r pair low high H fs old u pin vs rep tree
  obtain ⟨p,mp,d,md,lo,hi,_⟩ :=
    local_pivot sc rp nd sm lim sel count l r pair low high u pin vs rep
  obtain ⟨w,mw,gain,vis,len⟩ :=
    Prefix.line_visits sc rp nd sm lim sel count l r pair u pin vs rep tree p mp d md
  refine ⟨p,mp,d,md,lo,hi,w,mw,gain,vis,?_⟩
  have pos := nonneg_rates J B x (ends pair).1
  have hist := (record J B pos).1
  have add : ∀ v, onPath H v → onPath p.1 v :=
    before (u:=u) (G:=p.2) (front:=order J x y B H (rowArcs J x B M ds m r) r) mp
  intro z fixed
  exact amount (len z fixed) (earned hist (pruned hist H) tree pos add)
    (slope J x y B M ds m l vs _ (reward I x y xs)) (line_le rp nd sm lim sel l pos vs rep)

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
