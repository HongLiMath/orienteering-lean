import Orienteering.BandContactVisits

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
private theorem contact_payment {w c d b u f k r q z p s t n T D a : Rat}
    (tidy : w ≤ n) (len : n ≤ c) (bill : c + 4*f ≤ 2*b+4*z*(q-r)+s+t+2*D+2*T)
    (eq : 2*b+s = 4*u) (old : p = d-4*k)
    (lineEq : a = d+2*(u+z*(q-r)-f-k)) :
    w+d ≤ 2*a+2*T+(t-p)+2*D := by
  grind

theorem contact_line (sc : Scales (extra+3) (variationFactor q) E)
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
    ∃ w ∈ trial sc I a R x y, value J d.1 ≤ reward I x y w ∧
      (∀ z ∈ d.1, M z → z ∈ route x y w) ∧
      length I x y w + total (metric I) H ≤ 2*line J x y B M ds m l vs (lower J d)+2*c+
        (charge J fs vs p.1 - charge J fs vs H) + 2*Pivot.Contact.loss (Growth.Completion.keep J p.1 fs) fs d.2 := by
  intro M J ds B m l r pair H fs u pin vs rep tree
  rintro ⟨F,G⟩ mp d md
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  let Z := zoneOf M B
  let H' := rowArcs J x B M ds m r
  have fixed : B x := mark_start ..
  have lp := nonneg_rates J B x (ends pair).1
  have legal : Z.Legal (steps x y xs) := channel_steps all
  obtain ⟨left,ok,_,_⟩ := constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixed lp (cap_bound J x) (Nat.succ_pos m)
  have hist := (record J B lp).1
  obtain ⟨rows,lg⟩ := hist.ledger
  obtain ⟨par,paths,i,j,mv⟩ := loop_valid (vs:=order J x y B H H' r) (F:=F) (G:=G)
    (Euler.transfer (Euler.base x y qs) left.net) (rep.paths left) pin (rep u pin) mp
  obtain ⟨w,mw,vis,bill⟩ := touched_visits mv par paths (loop_links tree mp) fixed (xs:=J.vertices)
    (fun w _ => all_vertices J x y w) lp lg md
  have re : value J d.1 ≤ reward J x y w := value_mono J (fun _ m => vis m)
  obtain ⟨ld,rd⟩ := back_to I x (all _ (Strip.endpoints (Strip.route_ends x y xs)).2) w
  have mem := appears sel all count sc pair pin (F,G) mp w mw
  refine ⟨_,mem,Rat.le_trans (Rat.le_trans re rd) (tidy_reward I x y _),
    fun z hz keep => Prefix.through_map x y w keep (vis hz),?_⟩
  have fee : total (metric J) H = total (metric I) H := paid_edges ok I x
  rw [← fee]
  exact contact_payment (shortcut_length I x y (tidy_sublist x y _)) ld bill
    (exact_surcharge hist lg x y J.vertices) rfl rfl



end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
