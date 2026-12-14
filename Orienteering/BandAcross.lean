import Orienteering.BandNeighbor

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}

private theorem end_bill {c d u f k l w b g r s e h j m a t : Rat}
    (short : c ≤ d) (step : d+u ≤ 2*f + (h + w + 1010*t))
    (bill : f + 2*k ≤ b+2*l*r-s+2*m)
    (long : 2*w+g ≤ 2*h) (discount : h-j ≤ e+a)
    (red : j ≤ 2*k) (flow : a ≤ t) (mesh : m ≤ t) :
    c+u+g/2 ≤ 2*b+4*l*r-2*s+(2*e + 1016*t) := by
  have half : g/2*2 = g := Rat.div_mul_cancel (by decide)
  grind

def reference (J : Instance V) (Z : Zone V) (fs : List (Frame V))
    (ds : List (V × V)) (u v : V) (ys : List V) :=
  objective (metric J) (Zone.pool J Z fs ds) 1 (steps u v ys)

/-- Repricing uses the actual forest and the actual flow at r.
Only the coefficient of the reward difference is changed to l. -/
theorem Interior.right (d : Interior I a x y u v R t xs ys)
    (nn : 0 ≤ t) (rp : 0 < R)
    (nd : (route x y xs).Nodup) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route u v ys) qs) (count : qs.length ≤ k) :
    let J := common I (I.d a) x [u,v] t nn
    let ds := requests u v qs
    let B := mark x y u v ds
    let Z := channel I (I.d a) u v t B
    let m := ticks I.vertices.length
    ∀ l r, Consecutive (rates J B x m) l r →
      let g := Growth.run J B r
      let E := reference J Z g.periods ds u v ys
      let w := ordinary I a x y [u,v] t nn [(x,u),(v,y)]
        (arcs (solve J x B r Z ds (m+1))) B r
      let credit := level J B x Z ds (m+1) r
      w ∈ survey I a x y t nn (m+1) m k ∧ credit ≤ reward I x y w ∧
      ∃ rows, Ledger J B r g.periods g.last rows ∧
        length I x y w + (I.d a y - I.d a x) + Transport.span I qs/2 ≤
        2*length I x y xs + 4*l*(credit - reward I x y xs) -
          2*slack J.d (J.vertices.flatMap rows) x y xs + (2*E + 1016*t) := by
  intro J ds B Z m l r pair g E w credit
  have mem := (Param.endpoints pair).2
  have pos := nonneg_rates J B x mem
  have listed := (d.survey_contains nn sel count (m+1) m r mem).1
  have localLim := sub_limit lim d.sub
  have size := Scales.steps_le J (nd.sublist d.sub.sublist)
  have fixedX : B x := mark_start ..
  let ts := solve J x B r Z ds (m+1)
  let H := arcs ts
  obtain ⟨paired,ok,pay,_⟩ := constrained (sel.simultaneous rp localLim) size (d.inside nn B)
    fixedX pos (cap_bound J x) (Nat.succ_pos m)
  let b := plan I (I.d a) x y [u,v] t [(x,u),(v,y)] H
  let us := Growth.Completion.keep J H g.periods
  let es := real J H g.periods us
  have setup := d.setup paired ok
  have hist := (record J B pos).1
  have span := Growth.connected J pos fixedX
  have pr := Growth.Completion.pruned hist H
  obtain ⟨rows,lg⟩ := hist.ledger
  have bill := reprice hist lg fixedX span (anchored_flow J x y u v paired)
    (d.includes sel) (adjacent J B x m pair)
  obtain ⟨ce,le⟩ := actual_price (b:=b) (setup.install nn)
    (fun {_} e => pr.fixed e) (Gap.forest_spans pr span)
  obtain ⟨short,re⟩ := return_common nn setup.last x (b.choose J us es)
  refine ⟨listed,?_,rows,lg,?_⟩
  · apply Rat.le_trans _ re
    change value J us ≤ _
    rw [Strip.same_value]
    unfold members at ce
    rw [← ce]; exact b.valid J _ _
  have endpoint : project I (I.d a) x [u,v] t b.y - project I (I.d a) x [u,v] t b.x =
      I.d a y - I.d a x := by
    change project I (I.d a) x [u,v] t y - project I (I.d a) x [u,v] t x = _
    unfold project
    rw [fixed setup.last,retract_first]
  have cost := change_eq d.bounds.1 d.bounds.2.1 I J (I.d a) t H
  change b.change J _ _ _ = _ at cost
  rw [endpoint,cost] at le
  have len : 2*(I.d a v-I.d a u) + Transport.span I qs ≤ 2*total (metric J) H := by
    have eq : total (metric J) H = total (metric I) H := channel_length nn d.centers.1 d.centers.2 ok x
    rw [eq]
    exact paired.reversal I a R (fun e me => localLim e (sel.mem e me) (sel.bad e me))
      sel.spaced sel.bad
  have red := redeem hist I (I.d a) t ts
  have err := flow_error nn setup.root fixedX pos Z ds
  have budget := mesh_budget nn setup.root
  obtain ⟨lenEq,reEq⟩ := d.contacts.intact nn
  rw [← lenEq,← reEq]
  exact end_bill short le bill len pay red err budget

end Orienteering.Discount.Carve.Band.Boundary
