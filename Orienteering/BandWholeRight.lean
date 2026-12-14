import Orienteering.BandWholeError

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

private theorem right_bill {c d u f k l b g r s e h j m a t p o : Rat}
    (short : c ≤ o) (next : o ≤ d) (step : d+u ≤ 2*f + (h+u))
    (bill : f + 2*k ≤ b+2*l*r-s+2*m)
    (long : 2*p+g ≤ 2*h) (discount : h-j ≤ e+a)
    (red : j ≤ 2*k) (flow : a ≤ t/8) (mesh : m ≤ t/8) :
    c+p+g/2 ≤ 2*b+4*l*r-2*s+(2*e + 6*(t/8)) := by
  have half : g/2*2 = g := Rat.div_mul_cancel (by decide)
  grind

theorem right (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ k) :
    let t := beta R
    let M := disk I x t
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let Z := zoneOf M B
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
      let g := Growth.run J B r
      let E := reference J Z g.periods ds x y xs
      let prize := level J B x Z ds (m+1) r
      ∃ rows, Ledger J B r g.periods g.last rows ∧
        ∃ w ∈ table I x y M (m+1) m k, prize ≤ reward I x y w ∧
          length I x y w + (I.d a y - I.d a x) + Transport.span I qs/2 ≤
            2*length I x y xs + 4*l*(prize - reward I x y xs) -
              2*slack J.d (J.vertices.flatMap rows) x y xs + (2*E + 6*(t/8)) := by
  intro t M J ds B Z m l r pair g E prize
  have nn := (beta_small rp).1
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  have mem := (Param.endpoints pair).2
  have pos := nonneg_rates J B x mem
  have fixedX : B x := mark_start ..
  let ts := solve J x B r Z ds (m+1)
  let H := arcs ts
  have legal : Z.Legal (steps x y xs) := channel_steps all
  obtain ⟨paired,ok,pay,_⟩ := constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixedX pos (cap_bound J x) (Nat.succ_pos m)
  let b := plan J (J.d x) x y [] 0 [] H
  let us := Growth.Completion.keep J H g.periods
  let es := real J H g.periods us
  have fit := setup J paired
  have hist := (record J B pos).1
  have span := Growth.connected J pos fixedX
  have pr := Growth.Completion.pruned hist H
  obtain ⟨rows,lg⟩ := hist.ledger
  have bill := reprice hist lg fixedX span (anchored_flow J x y x y paired)
    (includes sel) (adjacent J B x m pair)
  have priced := fit.install Rat.le_refl
  dsimp only at priced
  rw [empty_eq] at priced
  obtain ⟨ce,le⟩ := actual_price (b:=b) priced
    (fun {_} e => pr.fixed e) (Gap.forest_spans pr span)
  obtain ⟨short,re⟩ := return_common Rat.le_refl fit.last x (b.choose J us es)
  let w := ordinary J x x y [] 0 Rat.le_refl [] H B r
  obtain ⟨ld,rd⟩ := back_to I x (all _ (Strip.endpoints (Strip.route_ends x y xs)).2) w
  refine ⟨rows,lg,w.map (retract x M),?_,?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨ds,(Band.listed I x y count).2,?_⟩
    unfold series
    dsimp only
    rw [if_pos (legal_ds sel all B)]
    exact List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr ⟨w,.head _,rfl⟩⟩
  · apply Rat.le_trans _ rd
    apply Rat.le_trans _ re
    change value J us ≤ _
    rw [Strip.same_value]
    unfold members at ce
    rw [← ce]; exact b.valid J _ _
  have cost := change J x y H
  change b.change J _ _ _ = _ at cost
  rw [cost] at le
  have len : 2*(I.d a y-I.d a x) + Transport.span I qs ≤ 2*total (metric J) H := by
    have eq : total (metric J) H = total (metric I) H := paid_edges ok I x
    rw [eq]
    exact paired.reversal I a R (fun e me => lim e (sel.mem e me) (sel.bad e me))
      sel.spaced sel.bad
  have red := credit hist M ts
  have err := error I nn fixedX pos Z ds
  have budget := grid I x nn
  rw [← focused_length I x x y xs all,← focused_reward I x y xs all]
  exact right_bill ld short le bill len pay red err budget

end Whole

end Orienteering.Discount.Carve.Band.Boundary
