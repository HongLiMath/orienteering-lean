import Orienteering.BandAcross
import Orienteering.BandTight

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}

variable {gain fee credit bigger : Rat}

theorem Costly.raise (h : Costly I a R x y xs J A lam gain fee credit) (le : fee ≤ bigger) :
    Costly I a R x y xs J A lam gain bigger credit := by
  obtain ⟨rows,lg,b⟩ := h
  exact ⟨rows,lg,by grind⟩

theorem Jump.raise (h : Jump I a R x y xs J A lam es gain fee) (le : fee ≤ bigger) :
    Jump I a R x y xs J A lam es gain bigger := by
  rcases h with miss|⟨rows,lg,b⟩
  · exact .inl miss
  exact .inr ⟨rows,lg,by grind⟩

/-- The two grid errors have been paid. The right-hand ledger is still
evaluated at its own growth times, with the same multiplier as on the
left in the reward term. -/
def Pressure (I : Instance V) (a : V) (R : Rat) (x y : V) (xs : List V)
    (J : Instance V) (A : V → Bool) (Z : Zone V) (ds : List (V × V)) (u v : V)
    (ys : List V) (gain t : Rat) (m : Nat) :=
  let f := level J A x Z ds (m+1)
  let cost := fun l => 2*reference J Z (Growth.run J A l).periods ds u v ys
  let H := fun l => arcs (solve J x A l Z ds (m+1))
  (reward I x y xs ≤ f 0 ∧ Costly I a R x y xs J A 0 gain (cost 0+1012*t) (f 0)) ∨
    ∃ l r, Consecutive (rates J A x m) l r ∧ 0 ≤ l ∧ l ≤ r ∧
      f l < reward I x y xs ∧ reward I x y xs ≤ f r ∧
      Jump I a R x y xs J A l (H l) gain (cost l+1012*t) ∧
      ∃ rows, Ledger J A r (Growth.run J A r).periods (Growth.run J A r).last rows ∧
        gain/2 < targetSaving I a R x y xs + 4*l*(f r - reward I x y xs) -
          2*slack J.d (J.vertices.flatMap rows) x y xs + (cost r + 1016*t)

private theorem error_budget {w e : Rat} (le : w ≤ t) :
    2*(e+w) + 1010*t ≤ 2*e + 1012*t := by grind

private theorem deficit_bill {b w d s l r k g t f : Rat}
    (fail : 2*b < w+d+s) (le : w+d+g/2 ≤ 2*b+4*l*r-2*k+(f+1016*t)) :
    g/2 < s+4*l*r-2*k+(f+1016*t) := by grind

theorem Interior.pressure (d : Interior I a x y u v R t xs ys) (nn : 0 ≤ t)
    (rp : 0 < R) (nd : (route x y xs).Nodup) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route u v ys) qs) (count : qs.length ≤ k)
    (bad : Shortfall I a R x y xs
      (survey I a x y t nn (ticks I.vertices.length+1) (ticks I.vertices.length) k)) :
    let J := common I (I.d a) x [u,v] t nn
    let ds := requests u v qs
    let B := mark x y u v ds
    let Z := channel I (I.d a) u v t B
    Pressure I a R x y xs J B Z ds u v ys (Transport.span I qs) t (ticks I.vertices.length) := by
  intro J ds B Z
  let m := ticks I.vertices.length
  have root := d.contacts.retained (Strip.endpoints (Strip.route_ends x y xs)).1
  have fee_le (l : Rat) (pos : 0 ≤ l) :
      2*expense J Z (Growth.run J B l).periods ds u v ys (m+1)+1010*t ≤
        2*reference J Z (Growth.run J B l).periods ds u v ys+1012*t := by
    have err := flow_error nn root (mark_start x y u v ds) pos Z ds
    exact error_budget err
  rcases d.critical nn rp nd lim sel count (Nat.succ_pos m) m bad with
      ⟨high,pay⟩|⟨l,r,pair,nnl,lr,low,high,jump,_⟩
  · exact .inl ⟨high,pay.raise (fee_le 0 Rat.le_refl)⟩
  obtain ⟨mem,re,rows,lg,le⟩ := d.right nn rp nd lim sel count l r pair
  have fail := bad _ mem (Rat.le_trans high re)
  refine .inr ⟨l,r,pair,nnl,lr,low,high,jump.raise (fee_le _ nnl),rows,lg,?_⟩
  exact deficit_bill fail le

end Orienteering.Discount.Carve.Band.Boundary
