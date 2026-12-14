import Orienteering.BandSourceForest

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

private theorem regular_bill {c d u f k l b r s e h j m a t o z w : Rat}
    (short : c ≤ o) (next : o ≤ d) (step : d+u ≤ 2*f + (h+u))
    (bill : f+2*s+2*k ≤ 2*z+2*l*r+2*m)
    (discount : h-j ≤ e+a)
    (red : e+2*z+j ≤ b+2*w+2*k) (flow : a ≤ t/8) (mesh : m ≤ t/8) :
    c+h ≤ 2*b+4*l*r+4*(w-s)+6*(t/8) := by
  grind

theorem regular (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ k) :
    let t := beta R
    let M := disk I x t
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let Z := zoneOf M B
    let m := ticks I.vertices.length
    ∀ r ∈ rates J B x m, ∀ l η, Adjacent J l r (cap J x) η →
      (J.vertices.length:Rat)*η ≤ t/8 →
      ∀ vs, Covers J B (arcs (solve J x B r Z ds (m+1))) vs →
      let g := Growth.run J B r
      let prize := level J B x Z ds (m+1) r
        ∃ w ∈ table I x y M (m+1) m k, prize ≤ reward I x y w ∧
          length I x y w + total (metric I) (arcs (solve J x B r Z ds (m+1))) ≤
            2*length I x y xs + 4*l*(prize - reward I x y xs) +
              4*(prices g.periods (met (members vs)) - time g.periods) + 6*(t/8) := by
  intro t M J ds B Z m r mem l η adj budget vs rep g prize
  have nn := (beta_small rp).1
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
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
  have bill := forest hist lg fixedX span (rep.paths paired)
    (includes sel) adj
  have priced := fit.install Rat.le_refl
  dsimp only at priced
  rw [empty_eq] at priced
  obtain ⟨ce,le⟩ := actual_price (b:=b) priced
    (fun {_} e => pr.fixed e) (Gap.forest_spans pr span)
  obtain ⟨short,re⟩ := return_common Rat.le_refl fit.last x (b.choose J us es)
  let w := ordinary J x x y [] 0 Rat.le_refl [] H B r
  obtain ⟨ld,rd⟩ := back_to I x (all _ (Strip.endpoints (Strip.route_ends x y xs)).2) w
  refine ⟨w.map (retract x M),?_,?_,?_⟩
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
  have fee : total (metric J) H = total (metric I) H := paid_edges ok I x
  have red := source_price hist rep xs
  have err := error I nn fixedX pos Z ds
  rw [← focused_length I x x y xs all,← focused_reward I x y xs all]
  rw [← fee]
  exact regular_bill ld short le bill pay red err budget


end Whole

end Orienteering.Discount.Carve.Band.Boundary
