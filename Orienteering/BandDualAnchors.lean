import Orienteering.BandDualBase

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

omit [DecidableEq V] in
theorem trail_bound (J : Instance V) (p : Trail x y es) :
    J.d x y ≤ total (metric J) es := by
  induction p with
  | nil x => simp [J.diag,total,Rat.le_refl]
  | @cons v x y es _ ih =>
    have tr := J.triangle x v y
    rw [total]
    change J.d x y ≤ J.d x v + _
    grind

omit [DecidableEq V] in
theorem anchor_bound (J : Instance V) (p : Pieces x y qs es) :
    total (metric J) (requests x y qs) ≤ total (metric J) es := by
  induction p with
  | base tr =>
    have h := trail_bound J tr
    simp only [requests,total,metric,Rat.add_zero] at *
    exact h
  | @step u v r zs es mid tail _ one two ih =>
    have h := trail_bound J one
    have k := trail_bound J two
    have e := J.symm u v
    rw [requests,total,total,total_append,total_append]
    change J.d v r + (J.d v u + _) ≤ _
    grind

omit [DecidableEq V] in
theorem via_anchors (rp : 0 < R) (lim : Strip.Limited I a R (route x y xs))
    (sel : Selection I a R (route x y xs) qs) :
    total (metric I) (requests x y qs) ≤ length I x y xs := by
  rw [← steps_length]
  exact anchor_bound I (sel.simultaneous rp lim)

end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
