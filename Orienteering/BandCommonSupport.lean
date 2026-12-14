import Orienteering.BandCommonQuota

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

theorem at_pruned (hist : History J A r fs s) (pr : Pruned hist G Y) (x y : V) :
    prices fs (met (vertices x y J.vertices)) + r*(value J Y - reward J x y J.vertices) =
      costOn fs Y := by
  obtain ⟨rows,lg⟩ := hist.ledger
  let all := route x y J.vertices
  have pay := ordinary_payment (X:=members Y) (F:=members all)
    (lg.allocation hist (fun _ h => pr.fixed h)) (fun w => .inl (all_vertices J x y w))
  have le := Rebate.reward_growth (ys:=all) hist pr (fun w _ => all_vertices J x y w)
  change costOn fs all + r*(value J Y - value J all) = costOn fs Y
  unfold costOn
  rw [lg.met_eq,lg.met_eq,Strip.same_value,Strip.same_value] at le ⊢
  unfold members at le pay ⊢
  rw [Rat.mul_zero] at pay
  grind

private theorem payment {u b v k h f r w g e c l a t : Rat}
    (priced : v-u ≤ l*(a-t)+c) (flow : h-r ≤ f+e)
    (discount : f+2*u+r ≤ b+2*w+2*k) (err : e ≤ g) :
    h+2*(v-w-k) ≤ b+g+2*l*(a-t)+2*c := by grind

theorem at_comparison (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    let f := level J B x (zoneOf M B) ds (m+1)
    ∀ l r, Consecutive (rates J B x m) l r →
    ∀ vs, Covers J B (rowArcs J x B M ds m r) vs →
      line J x y B M ds m r vs (f r) ≤ length I x y xs + beta R/8 +
        2*l*(f r-reward I x y xs)+2*((J.vertices.length:Rat)*mesh J x m) := by
  intro M J ds B m f l r pair vs rep
  have nn := (beta_small rp).1
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  let Z := zoneOf M B
  have fixed : B x := mark_start ..
  have legal : Z.Legal (steps x y xs) := channel_steps all
  have pos := nonneg_rates J B x (ends pair).2
  obtain ⟨_,_,pay,_⟩ := constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixed pos (cap_bound J x) (Nat.succ_pos m)
  have hist := (record J B pos).1
  have pr := pruned hist (rowArcs J x B M ds m r)
  have le := earlier_price (X:=route x y xs) hist pr fixed (adjacent J B x m pair) (includes sel)
  rw [← focused_length I x x y xs all,← focused_reward I x y xs all]
  have eq : prices (Growth.run J B r).periods (met (vertices x y J.vertices)) +
      r*(f r-reward J x y J.vertices) = _ := at_pruned hist pr x y
  simp only [line]
  rw [eq]
  exact payment le pay (source_price hist rep xs) (error I nn fixed pos Z ds)

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
