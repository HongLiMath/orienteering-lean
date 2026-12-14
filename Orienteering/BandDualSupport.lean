import Orienteering.BandDualLine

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

private theorem bill_line {u b v k h f r w s e g : Rat}
    (priced : v+s ≤ u) (flow : h-r ≤ f+e)
    (discount : f+2*u+r ≤ b+2*w+2*k) (err : e ≤ g) :
    h+2*(v+s-w-k) ≤ b+g := by grind

theorem line_le (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) :
    let M := disk I x (beta R)
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let m := ticks I.vertices.length
    ∀ l, 0 ≤ l → ∀ vs, Covers J B (rowArcs J x B M ds m l) vs →
      line J x y B M ds m l vs (reward I x y xs) ≤ length I x y xs + beta R/8 := by
  intro M J ds B m l lp vs rep
  have nn := (beta_small rp).1
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  let Z := zoneOf M B
  have fixed : B x := mark_start ..
  have legal : Z.Legal (steps x y xs) := channel_steps all
  obtain ⟨_,_,pay,_⟩ := constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixed lp (cap_bound J x) (Nat.succ_pos m)
  have hist := (record J B lp).1
  obtain ⟨rows,lg⟩ := hist.ledger
  rw [← focused_length I x x y xs all,← focused_reward I x y xs all]
  exact bill_line (all_price hist lg (includes sel)) pay (source_price hist rep xs)
    (error I nn fixed lp Z ds)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
