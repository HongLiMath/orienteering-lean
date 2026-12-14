import Orienteering.BandRebate

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}

def Covered (I : Instance V) (a x y : V) (xs : List V)
    (J : Instance V) (A : V → Bool) (lam : Rat) (H : List (V × V))
    (gain fee : Rat) (ws : List (List V)) : Prop :=
  let g := Growth.run J A lam
  ∃ rows, Ledger J A lam g.periods g.last rows ∧
  ∀ rule ∈ rules H g.periods, ∀ r, value J (Growth.Completion.keep J H g.periods) < r →
    r ≤ value J (larger J H g.periods rule) →
    ∃ w ∈ ws, r ≤ reward I x y w ∧
      length I x y w + (I.d a y - I.d a x) + gain/2 ≤
        2*length I x y xs + 4*lam*(r - reward I x y xs) +
        surcharge J rows g.periods x y xs + fee

theorem Covered.more {gain fee : Rat} {us ws : List (List V)}
    (d : Covered I a x y xs J A lam es gain fee us) (sub : us ⊆ ws) :
    Covered I a x y xs J A lam es gain fee ws := by
  obtain ⟨rows,l,c⟩ := d
  refine ⟨rows,l,?_⟩
  intro rule m r lo hi
  obtain ⟨w,f,re,le⟩ := c rule m r lo hi
  exact ⟨w,sub f,re,le⟩

theorem Interior.apply_flow (d : Interior I a x y u v R t xs ys)
    (nn : 0 ≤ t) (pos : 0 ≤ lam) (lim : Strip.Limited I a R (route u v ys))
    (sel : Selection I a R (route u v ys) qs) (paired : Paired (requests u v qs) ts)
    (inside : (channel I (I.d a) u v t A).Legal (arcs ts))
    (fee : Rat) :
    let J := common I (I.d a) x [u,v] t nn
    let ds := requests u v qs
    let B := mark x y u v ds
    let Z := channel I (I.d a) u v t B
    let bs := Zone.pool J Z (Growth.run J B lam).periods ds
    total (metric J) (arcs ts) - rebate bs ts ≤ fee →
    Covered I a x y xs J B lam (arcs ts) (Transport.span I qs) (2*fee + 1010*t)
      (menu I (I.d a) x y [u,v] t nn [(x,u),(v,y)] (arcs ts) B lam) := by
  intro J ds B Z bs pay
  have fit := d.setup paired inside
  have anchored := anchored_flow J x y u v paired
  obtain ⟨_,rows,l,c⟩ := interpolate_original fit d.contacts nn pos anchored (d.includes sel)
  refine ⟨rows,l,?_⟩
  intro rule m r lo hi
  obtain ⟨w,mw,re,le⟩ := c rule m r lo hi
  refine ⟨w,mw,re,?_⟩
  have len : 2*(I.d a v-I.d a u) + Transport.span I qs ≤ 2*total (metric J) (arcs ts) := by
    rw [channel_length nn d.centers.1 d.centers.2 inside]
    exact paired.reversal I a R (fun e m => lim e (sel.mem e m) (sel.bad e m))
      sel.spaced sel.bad
  have red := redeem (record J B pos).1 I (I.d a) t ts
  rw [change_eq d.bounds.1 d.bounds.2.1] at le
  rw [← Rat.add_assoc _ (2*fee)]
  exact discount_bill len pay red le

end Orienteering.Discount.Carve.Band.Boundary
