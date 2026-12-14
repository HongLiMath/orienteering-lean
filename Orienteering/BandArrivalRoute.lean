import Orienteering.BandArrivalChoose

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
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

variable {ps : List (Pairs V × Pairs V)} {Q : Pairs V × Pairs V → Prop} {N b₀ : Rat}

private theorem estimate {w h g c j z a l v k t e d o b : Rat}
    (le : w+h ≤ 2*g+2*c+j+2*z) (eq : g = a+2*l*(v-k)) (bound : a ≤ t+e)
    (charge : 2*c+j+2*z ≤ d) (cost : d ≤ o+4*b) :
    w+h+4*l*(k-v) ≤ 2*(t+e)+o+4*b := by grind

/-- At a genuine adjacent-row crossing the set of usable insertions is
nonempty. The same integral walk earns the quota and satisfies the
bound involving all these insertions. -/
theorem at_crossing (sc : Scales (extra+3) (variationFactor q) E)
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
    let G := rowArcs J x B M ds m r
    let fs := (Growth.run J B l).periods
    let k := reward I x y xs
    let f := level J B x (zoneOf M B) ds (m+1)
    f l < k → k ≤ f r →
    ∀ u, B u → ∀ vs, Covers J B H vs → Pivot.Links J B H vs φ c →
    let P := serves J B x y l k
    let ps := changes J x y B M ds m l r u
    1 < factor P ps ∧
    ∃ p ∈ ps, P p ∧ ∃ v ∈ order J x y B H G r, ∃ i, Insert J B p.1 p.2 i v ∧
      ∃ d ∈ views J x y B l p.1 p.2, lower J d < k ∧ k ≤ value J d.1 ∧
      ∃ w ∈ trial sc I a R x y, k ≤ reward I x y w ∧
        (∀ z ∈ d.1, M z → z ∈ route x y w) ∧
        length I x y w + total (metric I) H + 4*l*(k-lower J d) ≤
          2*(length I x y xs+beta R/8) + overhead J fs H p.1 c v +
            4*share J B x m l r H G u y P := by
  intro M J ds B m l r pair H G fs k f low high u pin vs rep tree P ps
  have hit : ∃ p ∈ loop H u (order J x y B H G r), P p := by
    obtain ⟨p,mp,d,md,a,b,_⟩ := local_pivot sc rp nd sm lim sel count l r pair low high u pin vs rep
    exact ⟨p,mp,d,md,a,b⟩
  have fixed : B x := mark_start ..
  obtain ⟨p,mp,serv,v,mv,i,ins,price⟩ := choose fixed pin pair tree hit
  obtain ⟨d,md,lo,hi⟩ := serv
  obtain ⟨w,mw,re,vis,le⟩ := contact_line sc rp nd sm lim sel count l r pair
    u pin vs rep tree p mp d md
  have lp := nonneg_rates J B x (ends pair).1
  have step := wait_bound ins fixed y lp md H vs c
  have eq := Rebate.slope J x y B M ds m l vs (lower J d) k
  have bound := line_le rp nd sm lim sel l lp vs rep
  unfold contactFee at step
  exact ⟨factor_large hit,p,mp,⟨d,md,lo,hi⟩,v,mv,i,ins,d,md,lo,hi,w,mw,
    Rat.le_trans hi re,vis,estimate le eq bound step price⟩

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
