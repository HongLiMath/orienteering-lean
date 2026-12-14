import Orienteering.BandArrivalTailBill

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

variable {T : List V} {gs : List (Frame V)}

private theorem real_cost {w h g c j z a l v k t e d o f b n : Rat}
    (le : w+h ≤ 2*g+2*c+j+2*z)
    (eq : g = a+2*l*(v-k)) (bound : a ≤ t+e)
    (charge : 2*c+j+2*z ≤ d) (bill : d+4*l*(f-b)+4*n ≤ o) :
    w+h+4*l*(k-v+(f-b))+4*n ≤ 2*(t+e)+o := by grind

/-- For every quota bracket the algorithm contains an integral walk
retaining the vertices in the view. Both reward differences reduce
the bound, even when the rows have unrelated virtual edges. -/
theorem tail_route (sc : Scales (extra+3) (variationFactor q) E)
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
    ∃ p ∈ changes J x y B M ds m l r u, ∃ d ∈ views J x y B l p.1 p.2,
      lower J d < k ∧ k ≤ value J d.1 ∧
      ∃ pre v tail i, order J x y B H G r = pre ++ v::tail ∧ Insert J B p.1 p.2 i v ∧
      ∃ w ∈ trial sc I a R x y, k ≤ reward I x y w ∧
        (∀ w' ∈ d.1, M w' → w' ∈ route x y w) ∧
        ∀ z, B z → length I x y w + total (metric I) H + 4*l*(k-lower J d+(f r-f l)) +
          4*extraCost J B fs H ≤ 2*(length I x y xs+beta R/8) +
            (2*c+detour J u pre+2*length J v y tail+2*prices fs (across z v)) := by
  intro M J ds B m l r pair H G fs k f low high u pin vs rep tree
  obtain ⟨p,mp,d,md,lo,hi,_⟩ := local_pivot sc rp nd sm lim sel count l r pair low high u pin vs rep
  have fixed : B x := mark_start ..
  have last : B y := by simp [B,mark]
  have lp := nonneg_rates J B x (ends pair).1
  have up := nonneg_rates J B x (ends pair).2
  have legal : (zoneOf M B).Legal (steps x y xs) :=
    channel_steps (on_disk nd (Rat.le_of_lt rp) sm lim)
  have paid := (constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixed up (cap_bound J x) (Nat.succ_pos m)).1
  have pr : f r ≤ reward J x y (rightWalk J x y B G r) := right_prize sel paid up J
  obtain ⟨pre,v,tail,i,split,ins,bill⟩ := tail_bill (F:=p.1) (W:=p.2) (G:=G)
    (record J B lp).1 lp fixed last pin tree mp (f r) pr
  obtain ⟨w,mw,re,vis,le⟩ := contact_line sc rp nd sm lim sel count l r pair
    u pin vs rep tree p mp d md
  refine ⟨p,mp,d,md,lo,hi,pre,v,tail,i,split,ins,w,mw,Rat.le_trans hi re,vis,?_⟩
  intro z anchor
  have step := wait_bound ins fixed y lp md H vs c
  have eq := Rebate.slope J x y B M ds m l vs (lower J d) k
  have bound := line_le rp nd sm lim sel l lp vs rep
  unfold contactFee at step
  exact real_cost le eq bound step (bill z anchor)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
