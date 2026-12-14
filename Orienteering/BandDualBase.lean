import Orienteering.BandDualRoute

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
variable {φ : Prune.Region V → Rat}

private theorem price_base {c d u f h z k w v r a b s t : Rat}
    (back : c ≤ d) (short : d ≤ v) (step : v+u ≤ 2*f + (h+u))
    (bill : f+2*w+2*k ≤ 2*z+2*r*(a-b)+s)
    (eq : t = h+2*(z+r*(a-b)-w-k)) :
    c+h ≤ 2*t+2*s := by grind

theorem line_base (rp : 0 < R) (nd : (route x y xs).Nodup)
    (sm : Strip.Small I a R (route x y xs)) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) (count : qs.length ≤ k) :
    let t := beta R
    let M := disk I x t
    let J := focused I x M
    let ds := requests x y qs
    let B := mark x y x y ds
    let Z := zoneOf M B
    let m := ticks I.vertices.length
    ∀ r ∈ rates J B x m, 
      ∀ vs, Covers J B (arcs (solve J x B r Z ds (m+1))) vs →
      Pivot.Links J B (arcs (solve J x B r Z ds (m+1))) vs φ c →
      let prize := level J B x Z ds (m+1) r
        ∃ w ∈ Whole.table I x y M (m+1) m k, prize ≤ reward I x y w ∧
          length I x y w + total (metric I) (arcs (solve J x B r Z ds (m+1))) ≤
            2*line J x y B M ds m r vs prize + 2*c := by
  intro t M J ds B Z m r mem vs rep tree prize
  let g := Growth.run J B r
  have all := on_disk nd (Rat.le_of_lt rp) sm lim
  have pos := nonneg_rates J B x mem
  have fixedX : B x := mark_start ..
  let ts := solve J x B r Z ds (m+1)
  let H := arcs ts
  have legal : Z.Legal (steps x y xs) := channel_steps all
  obtain ⟨paired,ok,_,_⟩ := constrained (sel.simultaneous rp lim)
    (Scales.steps_le J nd) legal fixedX pos (cap_bound J x) (Nat.succ_pos m)
  let b := plan J (J.d x) x y [] 0 [] H
  let us := Growth.Completion.keep J H g.periods
  let es := real J H g.periods us
  have fit := setup J paired
  have hist := (record J B pos).1
  have span := Growth.connected J pos fixedX
  have pr := Growth.Completion.pruned hist H
  obtain ⟨rows,lg⟩ := hist.ledger
  have adj : Adjacent J r r (cap J x) 0 :=
    ⟨Rat.le_refl,Rat.le_refl,fun z => by rw [Rat.add_zero]; exact Rat.le_refl⟩
  have bill := linked_forest hist lg fixedX span (rep.paths paired) tree
    (xs:=J.vertices) (fun w _ => all_vertices J x y w) adj
  simp only [Rat.mul_zero,Rat.add_zero] at bill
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
    unfold Whole.series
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
  rw [← fee]
  exact price_base ld short le bill rfl

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
