import Orienteering.BandSchedule

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}

def Ordinary (I : Instance V) (a x y : V) (xs : List V)
    (J : Instance V) (A : V → Bool) (lam gain fee credit : Rat) (ws : List (List V)) :=
  let g := Growth.run J A lam
  ∃ rows, Ledger J A lam g.periods g.last rows ∧
    ∃ w ∈ ws, credit ≤ reward I x y w ∧
      length I x y w + (I.d a y - I.d a x) + gain/2 ≤
        2*length I x y xs + 4*lam*(credit - reward I x y xs) -
        2*slack J.d (J.vertices.flatMap rows) x y xs + fee

theorem Interior.enumerated (d : Interior I a x y u v R t xs ys) (nn : 0 ≤ t)
    (rp : 0 < R) (nd : (route x y xs).Nodup) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route u v ys) qs) (count : qs.length ≤ k)
    (acc : 0 < h) (m : Nat) :
    let J := common I (I.d a) x [u,v] t nn
    let ds := requests u v qs
    let B := mark x y u v ds
    let Z := channel I (I.d a) u v t B
    let ws := survey I a x y t nn h m k
    ∀ l ∈ rates J B x m,
      let H := arcs (solve J x B l Z ds h)
      let E := expense J Z (Growth.run J B l).periods ds u v ys h
      Ordinary I a x y xs J B l (Transport.span I qs) (2*E + 1010*t)
        (level J B x Z ds h l) ws ∧
      Covered I a x y xs J B l H (Transport.span I qs) (2*E + 1010*t) ws := by
  intro J ds B Z ws l mem H E
  have pos := nonneg_rates J B x mem
  obtain ⟨hit,sub⟩ := d.survey_contains nn sel count h m l mem
  have localLim := sub_limit lim d.sub
  refine ⟨?_,(d.row_covers nn pos acc rp nd lim sel).more sub⟩
  have le : (steps u v ys).length ≤ J.vertices.length :=
    Scales.steps_le J (nd.sublist d.sub.sublist)
  obtain ⟨pair,ok,bill,_⟩ := constrained (sel.simultaneous rp localLim) le (d.inside nn B)
    (mark_start x y u v ds) pos (cap_bound J x) acc
  obtain ⟨re,rows,ledger,cost⟩ :=
    plain (d.setup pair ok) d.contacts nn pos (anchored_flow J x y u v pair) (d.includes sel)
  refine ⟨rows,ledger,_,hit,re,?_⟩
  have len : 2*(I.d a v-I.d a u) + Transport.span I qs ≤ 2*total (metric J) H := by
    have eq : total (metric J) H = total (metric I) H := channel_length nn d.centers.1 d.centers.2 ok x
    rw [eq]
    exact pair.reversal I a R (fun e m => localLim e (sel.mem e m) (sel.bad e m))
      sel.spaced sel.bad
  have red := redeem (record J B pos).1 I (I.d a) t (solve J x B l Z ds h)
  rw [change_eq d.bounds.1 d.bounds.2.1,Rat.sub_eq_add_neg
    (2*length I x y xs + 4*l*_) (2*slack ..)] at cost
  rw [← Rat.add_assoc _ (2*E),Rat.sub_eq_add_neg
    (2*length I x y xs + 4*l*_) (2*slack ..)]
  exact discount_bill len bill red cost

end Orienteering.Discount.Carve.Band.Boundary
